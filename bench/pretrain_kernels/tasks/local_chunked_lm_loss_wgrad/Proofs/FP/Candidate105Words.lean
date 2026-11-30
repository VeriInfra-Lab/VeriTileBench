import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Candidate105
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

theorem observeCandidate105 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 98304) (source : Filled s "candidate_vto_copy_14" 98304 (f32 zero32)) (peak : Filled s "candidate_vmax_7_value" 96 (f32 zero32)) :
    Filled (runCandidate105 rest rows s).val "candidate_vsub_23" rows (f32 zero32) := by
  intro i inside
  simp only [runCandidate105]
  rw [PointwiseScratch.dense_at rows "candidate_vsub_23" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%96)*1024+i%1024 < 96*1024 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 96 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  have group := Nat.mod_lt (i/1024) (show 0 < 96 by decide)
  rw [source _ ix,peak _ group,read_f32]
  change f32 (FP.sub .ieeeValue zero32 zero32)=_
  rw [entries.2.2.2.2.1]


#axiomsClean observeCandidate105
end
end VeriTile.Triton.FP.ChunkedLM.WGrad
