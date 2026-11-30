import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.MlaKeySource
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


theorem newMlaKeyMaskGradient_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 128) % 128) * 128) + (j.val % 128)) < 16384 := by
  omega

theorem newMlaKeyMaskGradient_bound_1 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def newMlaKeyMaskGradientRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (newMlaKeyMaskGradientWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyMaskGradientWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem newMlaKeyMaskGradient_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "candidate_vmasked_fill_1") (read0 : 16384≤b "candidate_vtriu") (read1 : 131072≤b "candidate_vsoftmax_backward_data") :
    Safety.traceSafeList (profile mla rest) b (newMlaKeyMaskGradientWidth n).surfaceBody s := by
  simp [newMlaKeyMaskGradientWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (newMlaKeyMaskGradient_bound_0 n j).trans_le read0)
    | (intro j; exact (newMlaKeyMaskGradient_bound_1 n j).trans_le read1)

theorem newMlaKeyMaskGradient_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (newMlaKeyMaskGradientRun n mla rest s).val.mem "candidate_vmasked_fill_1" j.val=Cell.mk .real ((profile mla rest).cast (some .fp32) .real .real (if ((s.mem "candidate_vtriu" ((((j.val / 128) % 128) * 128) + (j.val % 128))).read .bool) then (profile mla rest).literal (some .fp32) .real (0.0) else ((s.mem "candidate_vsoftmax_backward_data" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real))) := by
  simp only [newMlaKeyMaskGradientRun]
  rw [dense_at n "candidate_vmasked_fill_1" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem newMlaKeyMaskGradient_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vmasked_fill_1") (n ≤ i)) :
    (newMlaKeyMaskGradientRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [newMlaKeyMaskGradientRun]
  exact dense_frame n "candidate_vmasked_fill_1" _ _ r i outside

#axiomsClean newMlaKeyMaskGradient_safe
#axiomsClean newMlaKeyMaskGradient_cell

end
end VeriTile.Triton.FP.BaddbmmMask
