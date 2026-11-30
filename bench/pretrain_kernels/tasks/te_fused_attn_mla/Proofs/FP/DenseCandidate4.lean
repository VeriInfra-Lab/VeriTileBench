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

def candidate4Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (candidate4Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidate4Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem candidate4_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "candidate_vgt")  :
    Safety.traceSafeList (selected rest) b (candidate4Width n).surfaceBody s := by
  simp [candidate4Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)

theorem candidate4_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (candidate4Run n rest s).val.mem "candidate_vgt" j.val=Cell.mk .bool (decide (((j.val : Int)%128) > ((j.val : Int)/128)%128)) := by
  simp only [candidate4Run]
  rw [dense_at n "candidate_vgt" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem candidate4_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vgt") (n ≤ i)) :
    (candidate4Run n rest s).val.mem r i=s.mem r i := by
  simp only [candidate4Run]
  exact dense_frame n "candidate_vgt" _ _ r i outside

#axiomsClean candidate4_safe
#axiomsClean candidate4_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward
