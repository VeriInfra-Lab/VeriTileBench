import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate167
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

theorem observeCandidate167 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 65536) (lane : 64<rows) (word0 : s.mem "candidate_vadd_21" 64 = f32 one32) (word1 : s.mem "candidate_vmm_15" 64 = f32 zero32) :
    (runCandidate167 rest rows s).val.mem "candidate_vadd_27" 64 = f32 one32 := by
  let i : Nat := 64
  have inside : i<rows := lane
  simp only [runCandidate167]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_27" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  simp only [i,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd]
  rw [word0,word1,read_f32]
  change f32 (FP.add .ieeeValue one32 zero32)=_
  rw [gradient_arithmetic.2.2.2.2.2]


#axiomsClean observeCandidate167
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
