import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate2
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.ChunkedLM (model bf f32 Entire Filled read_bf read_f32 read_signed read_pred vocabulary_sum vocabulary_max
  vocabSize signed pred entries scale_literal select_literal one_literal)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph (best)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem observeCandidate2 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (selected : Filled s "candidate_vgt" 320 (pred Bool.true)) :
    Filled (runCandidate2 rest rows s).val "candidate_vto_copy" rows (f32 one32) := by
  intro i inside
  simp only [runCandidate2]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  simp only [selected i (inside.trans_le fit),read_pred,if_pos rfl]
  simp only [if_true,show (1.0 : ℝ)=1 by norm_num,one_literal]
  rfl


#axiomsClean observeCandidate2
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
