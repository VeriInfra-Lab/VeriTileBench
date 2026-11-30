import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.GradientKeyWidths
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

theorem keyCandidate13_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + ((j.val % 192) * 128) + ((j.val / 192) % 128)) < 196608 := by
  omega

def keyCandidate13Run (n : Nat) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (selected rest) (keyCandidate13Width n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [keyCandidate13Width,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  rfl

theorem keyCandidate13_safe (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "candidate_vto_copy_4") (read0 : 196608≤b "candidate_vbmm_3") :
    Safety.traceSafeList (selected rest) b (keyCandidate13Width n).surfaceBody s := by
  simp [keyCandidate13Width,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,ofFloat,toFloat]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (keyCandidate13_bound_0 n j).trans_le read0)

theorem keyCandidate13_cell (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (keyCandidate13Run n rest s).val.mem "candidate_vto_copy_4" j.val=Cell.mk .bf16 ((selected rest).cast none .real .bf16 ((s.mem "candidate_vbmm_3" ((((j.val / 98304) % 2) * 98304) + (((j.val / 24576) % 4) * 24576) + ((j.val % 192) * 128) + ((j.val / 192) % 128))).read .real)) := by
  simp only [keyCandidate13Run]
  rw [dense_at n "candidate_vto_copy_4" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem keyCandidate13_frame (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "candidate_vto_copy_4") (n ≤ i)) :
    (keyCandidate13Run n rest s).val.mem r i=s.mem r i := by
  simp only [keyCandidate13Run]
  exact dense_frame n "candidate_vto_copy_4" _ _ r i outside

#axiomsClean keyCandidate13_safe
#axiomsClean keyCandidate13_cell

end
end VeriTile.Triton.FP.TEMlaPair.Forward
