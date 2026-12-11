import bench.examples.Welford.FPEquiv
import bench.examples.Welford.Proofs.LegacyFPEquiv
import bench.support.FP.Rounded.ConstantWelford
namespace VeriTile.Bench.Examples.Welford.RoundedFP
open VeriTile Triton FP.Structural RoundedExt
open VeriTile.Bench.Examples.Welford.Kernels
open WelfordFPExecution (body initialCode outputCode kernel_body)
open RoundedExt.Single
open RoundedExt.ConstantWelford
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

private theorem fin_div_zero (a : ℝ) (h : 0<a) : back.binary (some .fp32) .real .div (.fin a) (.fin 0)=.posInf := by
  simp [back,FP.ScalarReduction.algebra,algebraOf,Rounding.apply,binaryExact,Ext.div,h,h.ne']
private theorem bf16_posInf : back.cast none .real .bf16 .posInf=.posInf := rfl
private theorem bf16_one : back.cast none .real .bf16 (.fin 1)=.fin 1 := back_store 1 |>.trans one8

/-- The actual uint64 conversion is kept, rather than imposing the Legacy
N < 2^64 premise. Both original reductions are still executed. -/
theorem twopass_wrap (N stride : Nat) (hN : 0<N) (wrap : N % 2^64=0) (s : State Ext)
    (mem : ∀ i, s.mem "x" i=Cell.mk .real (.fin 1)) :
    ∃ t, exec back (twopassWelfordKernel "x" "mean" "variance" N stride) s=some t ∧
      t.mem "mean" 0=Cell.mk .bf16 .posInf := by
  have hmod : N%18446744073709551616=0:=wrap
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  simp [twopassWelfordKernel,FP.Structural.exec,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    numeric,bop,store,State.write,TileShape.allIndices,TileShape.eraseAxis,Region.cast,ofFloat,toFloat,
    ComputeDType.eraseDType,mem,load_one,integralMod,hmod,nat_cast,sum_ones,fin_div_zero _ hp,bf16_posInf]

theorem twopass_safe (N stride : Nat) (s : State Ext) (bounds : RegionName→Nat)
    (pid : s.pids 0=0) (hx : ∀ i : Fin N,i.val<bounds "x")
    (hm : 0<bounds "mean") (hv : 0<bounds "variance") :
    TraceSafe back bounds (twopassWelfordKernel "x" "mean" "variance" N stride) s := by
  simp [TraceSafe,twopassWelfordKernel,ComputeKernel.surfaceBody,
    Safety.traceSafeList_unfold,Safety.stepSafe_unfold,Safety.safeExpr_unfold,Safety.safeCompute_unfold,
    Safety.safeOp_unfold,Safety.safeAddress_unfold,Safety.safeMask_unfold,Safety.addressSafe_unfold,
    Safety.maskActive_unfold,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,
    numeric,bop,TileShape.axisDim,TileShape.eraseAxis,pid,hx,hm,hv,State.setReg,store,Region.cast,
    ComputeDType.eraseDType]

theorem prefix_matches : initialCode = initialPattern := rfl
theorem body_matches (stride : Nat) : body "x" stride = bodyPattern stride := rfl

theorem output_run (N : Nat) (s : State Ext) (ready : OneReady N s) (pos : 0<N) :
    ∃ t,run back (outputCode "mean" "variance" N) s=some t ∧
      t.mem "mean" 0=Cell.mk .bf16 (.fin 1) := by
  have nz := Nat.ne_of_gt pos
  simp [outputCode,onlineWelfordKernel,ComputeKernel.surfaceBody,List.drop,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,numeric,bop,store,State.write,TileShape.allIndices,
    Region.cast,ofFloat,toFloat,integralMod,ready.mean,ready.variance,nz,bf16_one]

theorem output_safe (N : Nat) (s : State Ext) (ready : OneReady N s)
    (bounds : RegionName→Nat) (hm : 0<bounds "mean") (hv : 0<bounds "variance") :
    Safety.traceSafeList back bounds (outputCode "mean" "variance" N) s := by
  simp [outputCode,onlineWelfordKernel,ComputeKernel.surfaceBody,List.drop,
    Safety.traceSafeList_unfold,Safety.stepSafe_unfold,Safety.safeExpr_unfold,Safety.safeCompute_unfold,
    Safety.safeOp_unfold,Safety.safeAddress_unfold,Safety.safeMask_unfold,Safety.addressSafe_unfold,
    Safety.maskActive_unfold,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,
    State.setReg,numeric,bop,Region.cast,ComputeDType.eraseDType,ready.mean,ready.variance,
    store,TileShape.allIndices,hm,hv]

theorem online_ones (N stride : Nat) (pos : 0<N) (s : State Ext) (pid : s.pids 0=0)
    (mem : ∀ i, s.mem "x" i=Cell.mk .real (.fin 1))
    (bounds : RegionName→Nat) (hx : N≤bounds "x") (hm : 0<bounds "mean") (hv : 0<bounds "variance") :
    ∃ t,exec back (onlineWelfordKernel "x" "mean" "variance" N stride) s=some t ∧
      TraceSafe back bounds (onlineWelfordKernel "x" "mean" "variance" N stride) s ∧
      t.mem "mean" 0=Cell.mk .bf16 (.fin 1) := by
  obtain ⟨a,ra,ha,_⟩:=initial_run s pid mem
  obtain ⟨b,rb,sb,hb,_⟩:=loop_complete stride 0 N a ha bounds (by simpa using hx)
  simp only [Nat.zero_add] at rb sb hb
  obtain ⟨t,rt,vt⟩:=output_run N b hb pos
  refine ⟨t,?_,?_,vt⟩
  · change run back (onlineWelfordKernel "x" "mean" "variance" N stride).surfaceBody s=some t
    rw [kernel_body,prefix_matches,body_matches]
    rw [run_append,run_append,ra]
    simp only [Option.bind_some]
    simp only [run,step,rb,Option.bind_some]
    exact rt
  · unfold TraceSafe
    rw [kernel_body,prefix_matches,body_matches,List.append_assoc,Safety.traceSafeList_append]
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
        exact output_safe N b hb bounds hm hv

#axiomsClean twopass_wrap
#axiomsClean twopass_safe
#axiomsClean online_ones
end
end VeriTile.Bench.Examples.Welford.RoundedFP
