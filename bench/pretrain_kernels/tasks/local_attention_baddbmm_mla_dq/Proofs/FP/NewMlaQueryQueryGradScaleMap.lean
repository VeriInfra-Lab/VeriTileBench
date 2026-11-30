import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.MlaQuerySource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NumericalModel
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


theorem newMlaQueryQueryGradScale_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 24576) % 8) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192)) < 196608 := by
  omega

def newMlaQueryQueryGradScaleRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (newMlaQueryQueryGradScaleWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaQueryQueryGradScaleWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem newMlaQueryQueryGradScale_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "candidate_vmul") (read0 : 196608≤b "candidate_vbmm_2") :
    Safety.traceSafeList (profile mla rest) b (newMlaQueryQueryGradScaleWidth n).surfaceBody s := by
  simp [newMlaQueryQueryGradScaleWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (newMlaQueryQueryGradScale_bound_0 n j).trans_le read0)

theorem newMlaQueryQueryGradScale_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (newMlaQueryQueryGradScaleRun n mla rest s).val.mem "candidate_vmul" j.val=Cell.mk .bf16 ((profile mla rest).cast none .bf16 .bf16 ((profile mla rest).binary none .bf16 .mul ((s.mem "candidate_vbmm_2" ((((j.val / 24576) % 8) * 24576) + (((j.val / 192) % 128) * 192) + (j.val % 192))).read .bf16) ((profile mla rest).cast none .real .bf16 ((profile mla rest).literal none .real 0.07216878364870322)))) := by
  simp only [newMlaQueryQueryGradScaleRun]
  rw [dense_at n "candidate_vmul" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem newMlaQueryQueryGradScale_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vmul") (n ≤ i)) :
    (newMlaQueryQueryGradScaleRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [newMlaQueryQueryGradScaleRun]
  exact dense_frame n "candidate_vmul" _ _ r i outside

#axiomsClean newMlaQueryQueryGradScale_safe
#axiomsClean newMlaQueryQueryGradScale_cell

end
end VeriTile.Triton.FP.BaddbmmMask
