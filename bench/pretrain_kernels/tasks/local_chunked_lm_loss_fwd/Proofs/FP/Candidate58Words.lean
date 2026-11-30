import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate58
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

theorem observe_candidate58 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 32) (source : Filled s "candidate_vsub_10" 32 (f32 zero32)) (second : Filled s "candidate_vlog_3" 32 (f32 logVocab)) :
    Filled (runCandidate58 rest rows s).val "candidate_vsub_11" rows (f32 negativeLog) := by
  intro i inside
  simp only [runCandidate58]
  rw [PointwiseScratch.dense_at rows "candidate_vsub_11" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ok : i < 32 := by omega
  rw [source i (inside.trans_le fit),second i ok,read_f32]
  change f32 (FP.sub .ieeeValue zero32 logVocab)=_
  rw [entries.2.2.2.2.2.1]


#axiomsClean observe_candidate58
end
end VeriTile.Triton.FP.ChunkedLM
