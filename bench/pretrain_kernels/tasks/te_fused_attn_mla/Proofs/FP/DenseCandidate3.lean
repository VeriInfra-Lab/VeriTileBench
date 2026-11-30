import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Widths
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

theorem candidate3_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def candidate3Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (candidate3Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate3Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem candidate3_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "candidate_vmul") (read0 : 131072≤b "candidate_vbmm") :
    Safety.traceSafeList (selected rest) b (candidate3Width n).surfaceBody s := by
  simp [candidate3Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (candidate3_bound_0 n j).trans_le read0)

theorem candidate3_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (candidate3Run n rest s).val.mem "candidate_vmul" j.val=Cell.mk .real ((selected rest).cast (some .fp32) .real .real ((selected rest).binary (some .fp32) .real .mul ((s.mem "candidate_vbmm" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .real) ((selected rest).literal (some .fp32) .real 0.07216878364870323))) := by
  simp only [candidate3Run]
  rw [dense_at n "candidate_vmul" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem candidate3_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vmul") (n ≤ i)) :
    (candidate3Run n rest s).val.mem r i=s.mem r i := by
  simp only [candidate3Run]
  exact dense_frame n "candidate_vmul" _ _ r i outside

#axiomsClean candidate3_safe
#axiomsClean candidate3_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward
