import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original7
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

theorem observe_original7 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 327680) (source : Filled s "vto_copy_1" 327680 (f32 zero32)) (peak : Filled s "vmax_1_value" 320 (f32 zero32)) :
    Filled (runOriginal7 rest rows s).val "vsub" rows (f32 zero32) := by
  intro i inside
  simp only [runOriginal7]
  rw [PointwiseScratch.dense_at rows "vsub" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%320)*1024+i%1024 < 327680 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 320 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  have group := Nat.mod_lt (i/1024) (show 0 < 320 by decide)
  rw [source _ ix,peak _ group,read_f32]
  change f32 (FP.sub .ieeeValue zero32 zero32)=_
  rw [entries.2.2.2.2.1]


#axiomsClean observe_original7
end
end VeriTile.Triton.FP.ChunkedLM
