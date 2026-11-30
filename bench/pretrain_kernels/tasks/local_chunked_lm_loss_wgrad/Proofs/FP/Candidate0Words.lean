import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate0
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

theorem observeCandidate0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536) (weights : Entire s "parameter0" (bf plus16)) :
    Filled (runCandidate0 rest rows s).val "candidate_vmul" rows (bf plus16) := by
  intro i inside
  simp only [runCandidate0]
  rw [PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [weights _,read_bf,scale_literal]
  change bf (FP.mul .ieeeValue plus16 (FP.cast .bf16 .ieeeValue scaleWord))=_
  rw [entries.2.2.1]


#axiomsClean observeCandidate0
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
