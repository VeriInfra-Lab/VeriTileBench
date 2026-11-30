import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate165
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

theorem observeCandidate165 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 2048) (source : ∀ i, s.mem "input0" i = bf (inputWord i)) :
    ∀ token, token<rows/64 → (runCandidate165 rest rows s).val.mem "candidate_vto_copy_21" (token*64) = f32 (FP.cast .fp32 .ieeeValue (rowInput (288+token))) := by
  intro token tokenFit
  let i := token*64
  have inside : i<rows := by dsimp [i]; omega
  simp only [runCandidate165]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_21" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have inRows : token < 32 := by omega
  have address : (i/64%32)*64+i%64+18432 = (288+token)*64 := by
    have group : i/64=token := by dsimp [i]; omega
    have lane : i%64=0 := by dsimp [i]; omega
    rw [group, Nat.mod_eq_of_lt inRows, lane]
    omega
  try rw [←Nat.add_zero ((i/64%32)*64+i%64)]
  rw [address,source _,read_bf]
  change f32 (FP.cast .fp32 .ieeeValue (inputWord ((288+token)*64)))=_
  simp [inputWord]


#axiomsClean observeCandidate165
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
