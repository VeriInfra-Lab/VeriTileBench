import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.MlaKeySource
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

def newMlaKeySoftmaxGradientAddress (z lane : Nat) : Nat :=
  ((z/65536)%2)*65536 + ((z/16384)%4)*16384 + ((z/128)%128)*128 + lane%128

theorem newMlaKeySoftmaxGradient_input_bound (z lane : Nat) :
    newMlaKeySoftmaxGradientAddress z lane<131072 := by
  unfold newMlaKeySoftmaxGradientAddress
  omega

def newMlaKeySoftmaxGradientRows (n : Nat) (s : State Carrier) (r : RegionName) : Values Carrier .real [n,128] :=
  fun i=>(s.mem r (newMlaKeySoftmaxGradientAddress i.1.val i.2.1.val)).read .real

def newMlaKeySoftmaxGradientRaw (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) : Carrier :=
  let p := newMlaKeySoftmaxGradientRows n s "candidate_vsoftmax"
  let g := newMlaKeySoftmaxGradientRows n s "candidate_vto_copy_2"
  let w : Values Carrier .real [n,128] :=
    fun i=>M.binary (some .fp32) .real .mul (g i) (p i)
  let dot := M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w
  let gOwn := (s.mem "candidate_vto_copy_2" (newMlaKeySoftmaxGradientAddress j.val j.val)).read .real
  let pOwn := (s.mem "candidate_vsoftmax" (newMlaKeySoftmaxGradientAddress j.val j.val)).read .real
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
    (M.binary (some .fp32) .real .sub gOwn (dot (j,PUnit.unit))) pOwn)

def newMlaKeySoftmaxGradientRun (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M (newMlaKeySoftmaxGradientWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeySoftmaxGradientWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  rfl

theorem newMlaKeySoftmaxGradient_safe (n : Nat) (M : Algebra Carrier) (s : State Carrier)
    (b : RegionName→Nat) (prob : 131072≤b "candidate_vsoftmax") (grad : 131072≤b "candidate_vto_copy_2") (output : n≤b "candidate_vsoftmax_backward_data") :
    Safety.traceSafeList M b (newMlaKeySoftmaxGradientWidth n).surfaceBody s := by
  simp [newMlaKeySoftmaxGradientWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,TileShape.axisDim]
  repeat' apply And.intro
  all_goals first
    | (intro i j; exact (newMlaKeySoftmaxGradient_input_bound i.val j.val).trans_le prob)
    | (intro i j; exact (newMlaKeySoftmaxGradient_input_bound i.val j.val).trans_le grad)
    | (intro i; exact (newMlaKeySoftmaxGradient_input_bound i.val i.val).trans_le grad)
    | (intro i; exact (newMlaKeySoftmaxGradient_input_bound i.val i.val).trans_le prob)
    | (intro i; exact i.isLt.trans_le output)

theorem newMlaKeySoftmaxGradient_cell (n : Nat) (M : Algebra Carrier) (loads : M.fp32Load=id)
    (s : State Carrier) (j : Fin n) :
    (newMlaKeySoftmaxGradientRun n M s).val.mem "candidate_vsoftmax_backward_data" j.val=Cell.mk .real (newMlaKeySoftmaxGradientRaw n M s j) := by
  simp only [newMlaKeySoftmaxGradientRun]
  rw [dense_at n "candidate_vsoftmax_backward_data" _ _ j.val j.isLt]
  simp [newMlaKeySoftmaxGradientRaw,newMlaKeySoftmaxGradientRows,newMlaKeySoftmaxGradientAddress,loads,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv]
  all_goals rfl

theorem newMlaKeySoftmaxGradient_frame (n : Nat) (M : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vsoftmax_backward_data") (n ≤ i)) :
    (newMlaKeySoftmaxGradientRun n M s).val.mem r i=s.mem r i := by
  simp only [newMlaKeySoftmaxGradientRun]
  exact dense_frame n "candidate_vsoftmax_backward_data" _ _ r i outside

#axiomsClean newMlaKeySoftmaxGradient_safe
#axiomsClean newMlaKeySoftmaxGradient_cell
end
end VeriTile.Triton.FP.BaddbmmMask
