import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate157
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

theorem observeCandidate157 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 32768) (source : Filled s "candidate_vneg_23" 32768 (f32 one32)) :
    AtClassOne (runCandidate157 rest rows s).val "candidate_vadd_24" (rows/1024) (f32 one32) := by
  intro token tokenFit
  let i := token*1024+1
  have inside : i<rows := by dsimp [i]; omega
  simp only [runCandidate157]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_24" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have inRows : token < 32 := by omega
  have address : (i/1024%32)*1024+i%1024 = token*1024+1 := by
    have group : i/1024=token := by dsimp [i]; omega
    have lane : i%1024=1 := by dsimp [i]; omega
    rw [group, Nat.mod_eq_of_lt inRows, lane]
  rw [address,source _ (by omega),read_f32]
  rw [show (0.0 : ℝ)=0 by norm_num,zero_literal rest _ _ (by decide)]
  change f32 (FP.add .ieeeValue one32 zero32)=_
  rw [gradient_arithmetic.2.2.2.2.2]


#axiomsClean observeCandidate157
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
