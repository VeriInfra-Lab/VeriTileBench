import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original10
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

theorem observe_original10 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (source : Filled s "vsum_1" 320 (f32 vocabSize)) :
    Filled (runOriginal10 rest rows s).val "vlog" rows (f32 logVocab) := by
  intro i inside
  simp only [runOriginal10]
  rw [PointwiseScratch.dense_at rows "vlog" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [source i (inside.trans_le fit),read_f32]
  erw [fp32_log_vocab]
  rfl


#axiomsClean observe_original10
end
end VeriTile.Triton.FP.ChunkedLM
