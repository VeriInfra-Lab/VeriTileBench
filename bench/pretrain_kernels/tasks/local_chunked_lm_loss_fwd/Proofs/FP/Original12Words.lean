import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original12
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

theorem observe_original12 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (source : Filled s "vgather" 320 (f32 zero32)) (second : Filled s "vmax_1_value" 320 (f32 zero32)) :
    Filled (runOriginal12 rest rows s).val "vsub_1" rows (f32 zero32) := by
  intro i inside
  simp only [runOriginal12]
  rw [PointwiseScratch.dense_at rows "vsub_1" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ok : i < 320 := by omega
  rw [source i (inside.trans_le fit),second i ok,read_f32]
  change f32 (FP.sub .ieeeValue zero32 zero32)=_
  rw [entries.2.2.2.2.1]


#axiomsClean observe_original12
end
end VeriTile.Triton.FP.ChunkedLM
