import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original8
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

theorem observe_original8 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 327680) (source : Filled s "vsub" 327680 (f32 zero32)) :
    Filled (runOriginal8 rest rows s).val "vexp" rows (f32 one32) := by
  intro i inside
  simp only [runOriginal8]
  rw [PointwiseScratch.dense_at rows "vexp" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%320)*1024+i%1024 < 327680 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 320 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  rw [source _ ix,read_f32]
  rfl


#axiomsClean observe_original8
end
end VeriTile.Triton.FP.ChunkedLM
