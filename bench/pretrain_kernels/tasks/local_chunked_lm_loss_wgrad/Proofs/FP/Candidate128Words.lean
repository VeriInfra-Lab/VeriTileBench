import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate128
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

theorem observeCandidate128 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 32768) (source : Filled s "candidate_vmm_13" 32768 (bf plus16)) :
    Filled (runCandidate128 rest rows s).val "candidate_vto_copy_18" rows (f32 zero32) := by
  intro i inside
  simp only [runCandidate128]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_18" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%32)*1024+i%1024 < 32*1024 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 32 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  rw [source _ ix,read_bf]
  change f32 (FP.cast .fp32 .ieeeValue plus16)=_
  rw [entries.1]


#axiomsClean observeCandidate128
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
