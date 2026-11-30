import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original14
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

theorem observe_original14 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (source : Filled s "vsub_2" 320 (f32 negativeLog)) :
    Filled (runOriginal14 rest rows s).val "vneg" rows (f32 logVocab) := by
  intro i inside
  simp only [runOriginal14]
  rw [PointwiseScratch.dense_at rows "vneg" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  rw [source i (inside.trans_le fit),read_f32]
  change f32 negativeLog.neg=_
  rw [entries.2.2.2.2.2.2.1]


#axiomsClean observe_original14
end
end VeriTile.Triton.FP.ChunkedLM
