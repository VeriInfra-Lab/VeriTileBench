import bench.examples.FusedLayerNorm.FPEquiv
import bench.examples.FusedLayerNorm.Proofs.LegacyFPEquiv
import bench.support.FP.Rounded.ConstantWelford
import bench.examples.FusedLayerNorm.Proofs.RoundedCountValues
namespace VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP
open VeriTile Triton FP.Structural RoundedExt
open VeriTile.Bench.Examples.FusedLayerNorm.Kernels
open LayerNormFPExecution (fused_body suffix)
open RoundedExt.Single RoundedExt.ConstantWelford
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

private theorem load_zero : back.fp32Load (.fin 0)=.fin 0 := back_load 0 |>.trans (nearestIn_zero f24)
private theorem store_zero : back.cast none .real .bf16 (.fin 0)=.fin 0 := back_store 0 |>.trans (nearestIn_zero f8)
private theorem prefix_matches : WelfordFPExecution.initialCode = initialPattern := rfl
private theorem body_matches (stride : Nat) : WelfordFPExecution.body "x" stride = bodyPattern stride := rfl

theorem twopass_nonzero (N stride : Nat) (eq : N=count) (s : State Ext)
    (pid : s.pids 0=0)
    (mx : ∀ i, s.mem "x" i=Cell.mk .real (.fin 1))
    (mg : ∀ i, s.mem "gamma" i=Cell.mk .real (.fin 1))
    (mb : ∀ i, s.mem "beta" i=Cell.mk .real (.fin 0)) :
    ∃ t w, exec back (twoPassLayerNormKernel "x" "gamma" "beta" "y" N stride 1) s=some t ∧
      (∀ i : Fin N, t.mem "y" i.val=Cell.mk .bf16 (.fin w)) ∧ w≠0 := by
  have hmod : N%18446744073709551616=1 := by rw [eq];exact count_wrap
  have var : (N:ℝ)*((1 + -(N:ℝ))*(1 + -(N:ℝ))) = batchVariance := by rw [eq];unfold batchVariance;ring
  obtain ⟨d,hd,dl,du⟩:=sqrt_rounded
  have dp : d≠0 := by intro e;rw [e] at dl;norm_num at dl
  obtain ⟨w,hw,wn⟩:=nonzero_batch_output
  rw [hd,back_div _ _ dp,back_mul] at hw
  have hval : back.cast none .real .bf16 (.fin ((1 + -(N:ℝ))*(1/d)))=.fin w := by
    rw [eq,←sub_eq_add_neg];exact hw
  have hinj : Function.Injective (fun i : TileIndex [N]=>i.1.val) := by
    rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h
    exact congrArg (fun f : Fin N => (f,())) (Fin.ext h)
  simp [twoPassLayerNormKernel,FP.Structural.exec,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    numeric,bop,bop_const,store,TileShape.eraseAxis,Region.cast,ofFloat,toFloat,ComputeDType.eraseDType,
    integralMod,hmod,nat_cast,pid,mx,mg,mb,load_one,load_zero,back_literal,
    sum_ones,sum_const,back_div,one_ne_zero,back_sub,back_add,back_mul,add_zero,mul_one,div_one,
    var,hd,dp,hval]
  refine ⟨w,?_,wn⟩
  intro i
  rw [State.scatter_readback _ _ _ _ (i,()) hinj]
  have total : back.reduceSum (some .fp32) (shape:=[N]) (0:Fin 1) Bool.false
      (fun _=>Ext.fin 1) = (fun _=>Ext.fin (N:ℝ)) := by
    funext k
    change TileIndex [] at k
    cases k
    exact sum_ones N
  rw [total]
  have meanFn : bop (back.binary (some .fp32) .real .div) (Broadcast.nil : Broadcast [] [] [])
      (fun _=>Ext.fin (N:ℝ)) (fun _=>Ext.fin 1) = (fun _=>Ext.fin (N:ℝ)) := by
    rw [bop_const,back_div _ _ one_ne_zero,div_one]
  erw [meanFn]
  have deltaFn : bop (back.binary (some .fp32) .real .sub) (Broadcast.scalarR : Broadcast [N] [] [N])
      (fun _=>Ext.fin 1) (fun _=>Ext.fin (N:ℝ)) = (fun _=>Ext.fin (1 + -(N:ℝ))) := by
    rw [bop_const,back_sub]
  erw [deltaFn]
  have sqFn : bop (back.binary (some .fp32) .real .mul) (Broadcast.nil.consSame : Broadcast [N] [N] [N])
      (fun _=>Ext.fin (1 + -(N:ℝ))) (fun _=>Ext.fin (1 + -(N:ℝ))) =
      (fun _=>Ext.fin ((1 + -(N:ℝ))*(1 + -(N:ℝ)))) := by
    rw [bop_const,back_mul]
  erw [sqFn,sum_const,back_div _ _ one_ne_zero,div_one,var,back_add,hd,back_div _ _ dp,back_mul,back_mul,mul_one,back_add,add_zero,hval]

theorem twopass_safe (N stride : Nat) (s : State Ext) (bounds : RegionName→Nat)
    (pid : s.pids 0=0)
    (hx : ∀ i:Fin N,i.val<bounds "x") (hg : ∀ i:Fin N,i.val<bounds "gamma")
    (hb : ∀ i:Fin N,i.val<bounds "beta") (hy : ∀ i:Fin N,i.val<bounds "y") :
    TraceSafe back bounds (twoPassLayerNormKernel "x" "gamma" "beta" "y" N stride 1) s := by
  simp [TraceSafe,twoPassLayerNormKernel,ComputeKernel.surfaceBody,
    Safety.traceSafeList_unfold,Safety.stepSafe_unfold,Safety.safeExpr_unfold,Safety.safeCompute_unfold,
    Safety.safeOp_unfold,Safety.safeAddress_unfold,Safety.safeMask_unfold,Safety.addressSafe_unfold,
    Safety.maskActive_unfold,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,
    numeric,bop,TileShape.axisDim,TileShape.eraseAxis,pid,hx,hg,hb,hy,State.setReg,store,Region.cast,
    ComputeDType.eraseDType]

private theorem suffix_run (N stride : Nat) (pos : 0<N) (wrap : N%2^64=1)
    (s : State Ext) (ready : OneReady N s)
    (mg : ∀ i, s.mem "gamma" i=Cell.mk .real (.fin 1))
    (mb : ∀ i, s.mem "beta" i=Cell.mk .real (.fin 0)) :
    ∃ t,run back (suffix "x" "gamma" "beta" "y" N stride 1) s=some t ∧
      ∀ i : Fin N,t.mem "y" i.val=Cell.mk .bf16 (.fin 0) := by
  have hmod : N%18446744073709551616=1:=wrap
  have neq:=Nat.ne_of_gt pos
  have hinj : Function.Injective (fun i : TileIndex [N]=>i.1.val) := by
    rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h
    exact congrArg (fun f : Fin N => (f,())) (Fin.ext h)
  simp [suffix,fusedLayerNormKernel,ComputeKernel.surfaceBody,List.drop,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,numeric,bop,bop_const,store,Region.cast,ofFloat,toFloat,
    ComputeDType.eraseDType,State.setReg,integralMod,hmod,nat_cast,
    ready.mean,ready.variance,ready.pid,ready.mem,mg,mb,neq,
    load_one,load_zero,back_literal,back_div,one_ne_zero,back_add,back_sub,back_mul,
    sqrt1,store_zero]
  intro i
  rw [State.scatter_readback _ _ _ _ (i,()) hinj]

private theorem suffix_safe (N stride : Nat) (s : State Ext) (ready : OneReady N s)
    (bounds : RegionName→Nat)
    (hx : ∀ i:Fin N,i.val<bounds "x") (hg : ∀ i:Fin N,i.val<bounds "gamma")
    (hb : ∀ i:Fin N,i.val<bounds "beta") (hy : ∀ i:Fin N,i.val<bounds "y") :
    Safety.traceSafeList back bounds (suffix "x" "gamma" "beta" "y" N stride 1) s := by
  simp [suffix,fusedLayerNormKernel,ComputeKernel.surfaceBody,List.drop,
    Safety.traceSafeList_unfold,Safety.stepSafe_unfold,Safety.safeExpr_unfold,Safety.safeCompute_unfold,
    Safety.safeOp_unfold,Safety.safeAddress_unfold,Safety.safeMask_unfold,Safety.addressSafe_unfold,
    Safety.maskActive_unfold,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,
    numeric,bop,State.setReg,Region.cast,ComputeDType.eraseDType,ready.mean,ready.variance,
    ready.pid,store,hx,hg,hb,hy]

theorem fused_zero (N stride : Nat) (pos : 0<N) (wrap : N%2^64=1)
    (s : State Ext) (pid : s.pids 0=0)
    (mx : ∀ i, s.mem "x" i=Cell.mk .real (.fin 1))
    (mg : ∀ i, s.mem "gamma" i=Cell.mk .real (.fin 1))
    (mb : ∀ i, s.mem "beta" i=Cell.mk .real (.fin 0))
    (bounds : RegionName→Nat) (len : N≤bounds "x")
    (hg : ∀ i:Fin N,i.val<bounds "gamma") (hb : ∀ i:Fin N,i.val<bounds "beta")
    (hy : ∀ i:Fin N,i.val<bounds "y") :
    ∃ t,exec back (fusedLayerNormKernel "x" "gamma" "beta" "y" N stride 1) s=some t ∧
      TraceSafe back bounds (fusedLayerNormKernel "x" "gamma" "beta" "y" N stride 1) s ∧
      ∀ i : Fin N,t.mem "y" i.val=Cell.mk .bf16 (.fin 0) := by
  obtain ⟨a,ra,ha,ma⟩:=initial_run s pid mx
  obtain ⟨b,rb,sb,ready,mem⟩:=loop_complete stride 0 N a ha bounds (by simpa using len)
  simp only [Nat.zero_add] at rb sb ready
  have m : b.mem=s.mem:=mem.trans ma
  obtain ⟨t,rt,vt⟩:=suffix_run N stride pos wrap b ready (by rw [m];exact mg) (by rw [m];exact mb)
  refine ⟨t,?_,?_,vt⟩
  · change run back (fusedLayerNormKernel "x" "gamma" "beta" "y" N stride 1).surfaceBody s=some t
    rw [fused_body,prefix_matches,body_matches]
    rw [run_append,run_append,ra]
    simp only [Option.bind_some,run,step,rb]
    exact rt
  · unfold TraceSafe
    rw [fused_body,prefix_matches,body_matches,List.append_assoc,Safety.traceSafeList_append]
    constructor
    · exact initial_safe s bounds
    · intro z hz
      have e:=Option.some.inj (ra.symm.trans hz)
      subst z
      rw [Safety.traceSafeList_append]
      constructor
      · simp only [Safety.traceSafeList_unfold,Safety.stepSafe_unfold,step,rb,sb,true_and]
      · intro q hq
        simp only [run,step,rb,Option.bind_some] at hq
        have e : b=q:=Option.some.inj hq
        subst q
        exact suffix_safe N stride b ready bounds (fun i=>lt_of_lt_of_le i.isLt len) hg hb hy

#axiomsClean twopass_nonzero
#axiomsClean twopass_safe
#axiomsClean fused_zero
end
end VeriTile.Bench.Examples.FusedLayerNorm.RoundedFP
