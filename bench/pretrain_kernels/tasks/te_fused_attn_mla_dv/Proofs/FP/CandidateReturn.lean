import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.CandidateReturnWidth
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

theorem valueCandidate9_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def valueCandidate9Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (valueCandidate9Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [valueCandidate9Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem valueCandidate9_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "out") (read0 : 131072≤b "candidate_vbmm_2") :
    Safety.traceSafeList (selected rest) b (valueCandidate9Width n).surfaceBody s := by
  simp [valueCandidate9Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (valueCandidate9_bound_0 n j).trans_le read0)

theorem valueCandidate9_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (valueCandidate9Run n rest s).val.mem "out" j.val=Cell.mk .bf16 (((s.mem "candidate_vbmm_2" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16)) := by
  simp only [valueCandidate9Run]
  rw [dense_at n "out" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem valueCandidate9_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "out") (n ≤ i)) :
    (valueCandidate9Run n rest s).val.mem r i=s.mem r i := by
  simp only [valueCandidate9Run]
  exact dense_frame n "out" _ _ r i outside

#axiomsClean valueCandidate9_safe
#axiomsClean valueCandidate9_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward
