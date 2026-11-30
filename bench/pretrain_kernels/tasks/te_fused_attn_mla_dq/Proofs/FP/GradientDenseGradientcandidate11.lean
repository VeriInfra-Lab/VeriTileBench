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

theorem gradientCandidate11_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def gradientCandidate11Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (gradientCandidate11Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [gradientCandidate11Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem gradientCandidate11_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "candidate_vmul_1") (read0 : 131072≤b "candidate_vmasked_fill_1") :
    Safety.traceSafeList (selected rest) b (gradientCandidate11Width n).surfaceBody s := by
  simp [gradientCandidate11Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (gradientCandidate11_bound_0 n j).trans_le read0)

theorem gradientCandidate11_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (gradientCandidate11Run n rest s).val.mem "candidate_vmul_1" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real ((selected rest).binary (some .fp32) .real .mul ((s.mem "candidate_vmasked_fill_1" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real) ((selected rest).literal (some .fp32) .real 0.07216878364870323))) := by
  simp only [gradientCandidate11Run]
  rw [dense_at n "candidate_vmul_1" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem gradientCandidate11_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vmul_1") (n ≤ i)) :
    (gradientCandidate11Run n rest s).val.mem r i=s.mem r i := by
  simp only [gradientCandidate11Run]
  exact dense_frame n "candidate_vmul_1" _ _ r i outside

#axiomsClean gradientCandidate11_safe
#axiomsClean gradientCandidate11_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward
