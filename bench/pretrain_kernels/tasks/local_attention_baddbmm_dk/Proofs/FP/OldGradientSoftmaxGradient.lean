import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalRowExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyGradientWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def oldGradientSoftmaxGradientAddress (z lane : Nat) : Nat :=
  ((z/262144)%2)*262144 + ((z/16384)%16)*16384 + ((z/128)%128)*128 + lane%128

theorem oldGradientSoftmaxGradient_input_bound (z lane : Nat) :
    oldGradientSoftmaxGradientAddress z lane<524288 := by
  unfold oldGradientSoftmaxGradientAddress
  omega

def oldGradientSoftmaxGradientRows (n : Nat) (s : State Carrier) (r : RegionName) : Values Carrier .real [n,128] :=
  fun i=>(s.mem r (oldGradientSoftmaxGradientAddress i.1.val i.2.1.val)).read .real

def oldGradientSoftmaxGradientRaw (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) : Carrier :=
  let p := oldGradientSoftmaxGradientRows n s "vsoftmax"
  let g := oldGradientSoftmaxGradientRows n s "vto_copy_2"
  let w : Values Carrier .real [n,128] :=
    fun i=>M.binary (some .fp32) .real .mul (g i) (p i)
  let dot := M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w
  let gOwn := (s.mem "vto_copy_2" (oldGradientSoftmaxGradientAddress j.val j.val)).read .real
  let pOwn := (s.mem "vsoftmax" (oldGradientSoftmaxGradientAddress j.val j.val)).read .real
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
    (M.binary (some .fp32) .real .sub gOwn (dot (j,PUnit.unit))) pOwn)

def oldGradientSoftmaxGradientRun (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M (oldGradientSoftmaxGradientWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldGradientSoftmaxGradientWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  rfl

theorem oldGradientSoftmaxGradient_safe (n : Nat) (M : Algebra Carrier) (s : State Carrier)
    (b : RegionName→Nat) (prob : 524288≤b "vsoftmax") (grad : 524288≤b "vto_copy_2") (output : n≤b "vsoftmax_backward_data") :
    Safety.traceSafeList M b (oldGradientSoftmaxGradientWidth n).surfaceBody s := by
  simp [oldGradientSoftmaxGradientWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  repeat' apply And.intro
  all_goals first
    | (intro i j; exact (oldGradientSoftmaxGradient_input_bound i.val j.val).trans_le prob)
    | (intro i j; exact (oldGradientSoftmaxGradient_input_bound i.val j.val).trans_le grad)
    | (intro i; exact (oldGradientSoftmaxGradient_input_bound i.val i.val).trans_le grad)
    | (intro i; exact (oldGradientSoftmaxGradient_input_bound i.val i.val).trans_le prob)
    | (intro i; exact i.isLt.trans_le output)

theorem oldGradientSoftmaxGradient_cell (n : Nat) (M : Algebra Carrier) (loads : M.fp32Load=id)
    (s : State Carrier) (j : Fin n) :
    (oldGradientSoftmaxGradientRun n M s).val.mem "vsoftmax_backward_data" j.val=Cell.mk .real (oldGradientSoftmaxGradientRaw n M s j) := by
  simp only [oldGradientSoftmaxGradientRun]
  rw [dense_at n "vsoftmax_backward_data" _ _ j.val j.isLt]
  simp [oldGradientSoftmaxGradientRaw,oldGradientSoftmaxGradientRows,oldGradientSoftmaxGradientAddress,loads,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv]
  all_goals rfl

theorem oldGradientSoftmaxGradient_frame (n : Nat) (M : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vsoftmax_backward_data") (n ≤ i)) :
    (oldGradientSoftmaxGradientRun n M s).val.mem r i=s.mem r i := by
  simp only [oldGradientSoftmaxGradientRun]
  exact dense_frame n "vsoftmax_backward_data" _ _ r i outside

#axiomsClean oldGradientSoftmaxGradient_safe
#axiomsClean oldGradientSoftmaxGradient_cell
end
end VeriTile.Triton.FP.BaddbmmMask
