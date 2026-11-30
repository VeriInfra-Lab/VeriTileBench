import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate107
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

theorem observeCandidate107 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 96) (upstream : Filled s "candidate_vneg_16" 96 (f32 vocabSize)) (total : Filled s "candidate_vsum_16" 96 (f32 vocabSize)) :
    Filled (runCandidate107 rest rows s).val "candidate_vdiv_2" rows (f32 one32) := by
  intro i inside
  simp only [runCandidate107]
  rw [PointwiseScratch.dense_at rows "candidate_vdiv_2" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [upstream _ (inside.trans_le fit),total _ (inside.trans_le fit),read_f32]
  change f32 (FP.div .ieeeValue vocabSize vocabSize)=_
  rw [nonlabel_gradient.2.1]


#axiomsClean observeCandidate107
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
