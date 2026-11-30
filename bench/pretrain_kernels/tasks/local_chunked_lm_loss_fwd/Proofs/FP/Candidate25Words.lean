import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate25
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

theorem observe_candidate25 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 96) (source : Filled s "candidate_vsum_3" 96 (f32 vocabSize)) :
    Filled (runCandidate25 rest rows s).val "candidate_vlog_1" rows (f32 logVocab) := by
  intro i inside
  simp only [runCandidate25]
  rw [PointwiseScratch.dense_at rows "candidate_vlog_1" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [source i (inside.trans_le fit),read_f32]
  erw [fp32_log_vocab]
  rfl


#axiomsClean observe_candidate25
end
end VeriTile.Triton.FP.ChunkedLM
