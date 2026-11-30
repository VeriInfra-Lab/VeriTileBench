import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Tiles

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observe_candidate2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (selected : Filled s "candidate_vgt" 320 (pred Bool.true)) :
    Filled (runCandidate2 rest rows s).val "candidate_vto_copy" rows (f32 one32) := by
  intro i inside
  simp only [runCandidate2]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have flag : (s.mem "candidate_vgt" i).read .bool = Bool.true := by
    rw [selected i (inside.trans_le fit),read_pred]
  erw [if_pos flag]
  have literal : (model rest).literal none .real 1.0=store32 one32 := by
    rw [show (1.0 : ℝ)=1 by norm_num,one_literal]
  rw [literal]
  rfl


#axiomsClean observe_candidate2
end
end VeriTile.Triton.FP.ChunkedLM
