import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientGradientWidths
import bench.support.FP.PointwiseScratch
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices

theorem gradientCandidate8_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def gradientCandidate8Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (gradientCandidate8Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [gradientCandidate8Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem gradientCandidate8_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "candidate_vto_copy_3") (read0 : 131072≤b "candidate_vbmm_2") :
    Safety.traceSafeList (selected rest) b (gradientCandidate8Width n).surfaceBody s := by
  simp [gradientCandidate8Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (gradientCandidate8_bound_0 n j).trans_le read0)

theorem gradientCandidate8_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (gradientCandidate8Run n rest s).val.mem "candidate_vto_copy_3" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .bf16 .real ((s.mem "candidate_vbmm_2" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16)) := by
  simp only [gradientCandidate8Run]
  rw [dense_at n "candidate_vto_copy_3" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem gradientCandidate8_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vto_copy_3") (n ≤ i)) :
    (gradientCandidate8Run n rest s).val.mem r i=s.mem r i := by
  simp only [gradientCandidate8Run]
  exact dense_frame n "candidate_vto_copy_3" _ _ r i outside

#axiomsClean gradientCandidate8_safe
#axiomsClean gradientCandidate8_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward
