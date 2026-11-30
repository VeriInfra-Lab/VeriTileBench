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

def newGradientSoftmaxGradientAddress (z lane : Nat) : Nat :=
  ((z/262144)%2)*262144 + ((z/16384)%16)*16384 + ((z/128)%128)*128 + lane%128

theorem newGradientSoftmaxGradient_input_bound (z lane : Nat) :
    newGradientSoftmaxGradientAddress z lane<524288 := by
  unfold newGradientSoftmaxGradientAddress
  omega

def newGradientSoftmaxGradientRows (n : Nat) (s : State Carrier) (r : RegionName) : Values Carrier .real [n,128] :=
  fun i=>(s.mem r (newGradientSoftmaxGradientAddress i.1.val i.2.1.val)).read .real

def newGradientSoftmaxGradientRaw (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) : Carrier :=
  let p := newGradientSoftmaxGradientRows n s "candidate_vsoftmax"
  let g := newGradientSoftmaxGradientRows n s "candidate_vto_copy_2"
  let w : Values Carrier .real [n,128] :=
    fun i=>M.binary (some .fp32) .real .mul (g i) (p i)
  let dot := M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w
  let gOwn := (s.mem "candidate_vto_copy_2" (newGradientSoftmaxGradientAddress j.val j.val)).read .real
  let pOwn := (s.mem "candidate_vsoftmax" (newGradientSoftmaxGradientAddress j.val j.val)).read .real
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
    (M.binary (some .fp32) .real .sub gOwn (dot (j,PUnit.unit))) pOwn)

def newGradientSoftmaxGradientRun (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M (newGradientSoftmaxGradientWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newGradientSoftmaxGradientWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  rfl

theorem newGradientSoftmaxGradient_safe (n : Nat) (M : Algebra Carrier) (s : State Carrier)
    (b : RegionName→Nat) (prob : 524288≤b "candidate_vsoftmax") (grad : 524288≤b "candidate_vto_copy_2") (output : n≤b "candidate_vsoftmax_backward_data") :
    Safety.traceSafeList M b (newGradientSoftmaxGradientWidth n).surfaceBody s := by
  simp [newGradientSoftmaxGradientWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  repeat' apply And.intro
  all_goals first
    | (intro i j; exact (newGradientSoftmaxGradient_input_bound i.val j.val).trans_le prob)
    | (intro i j; exact (newGradientSoftmaxGradient_input_bound i.val j.val).trans_le grad)
    | (intro i; exact (newGradientSoftmaxGradient_input_bound i.val i.val).trans_le grad)
    | (intro i; exact (newGradientSoftmaxGradient_input_bound i.val i.val).trans_le prob)
    | (intro i; exact i.isLt.trans_le output)

theorem newGradientSoftmaxGradient_cell (n : Nat) (M : Algebra Carrier) (loads : M.fp32Load=id)
    (s : State Carrier) (j : Fin n) :
    (newGradientSoftmaxGradientRun n M s).val.mem "candidate_vsoftmax_backward_data" j.val=Cell.mk .real (newGradientSoftmaxGradientRaw n M s j) := by
  simp only [newGradientSoftmaxGradientRun]
  rw [dense_at n "candidate_vsoftmax_backward_data" _ _ j.val j.isLt]
  simp [newGradientSoftmaxGradientRaw,newGradientSoftmaxGradientRows,newGradientSoftmaxGradientAddress,loads,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv]
  all_goals rfl

theorem newGradientSoftmaxGradient_frame (n : Nat) (M : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vsoftmax_backward_data") (n ≤ i)) :
    (newGradientSoftmaxGradientRun n M s).val.mem r i=s.mem r i := by
  simp only [newGradientSoftmaxGradientRun]
  exact dense_frame n "candidate_vsoftmax_backward_data" _ _ r i outside

#axiomsClean newGradientSoftmaxGradient_safe
#axiomsClean newGradientSoftmaxGradient_cell
end
end VeriTile.Triton.FP.BaddbmmMask
