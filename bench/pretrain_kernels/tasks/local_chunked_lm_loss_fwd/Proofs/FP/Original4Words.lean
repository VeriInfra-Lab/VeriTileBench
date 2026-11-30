import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original4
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

theorem observe_original4 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 327680) (source : Filled s "vmm" 327680 (bf plus16)) :
    Filled (runOriginal4 rest rows s).val "vto_copy_1" rows (f32 zero32) := by
  intro i inside
  simp only [runOriginal4]
  rw [PointwiseScratch.dense_at rows "vto_copy_1" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ix : (i/1024%320)*1024+i%1024 < 327680 := by
    have blocks := Nat.mod_lt (i/1024) (show 0 < 320 by decide)
    have lane := Nat.mod_lt i (show 0 < 1024 by decide)
    omega
  rw [source _ ix,read_bf]
  change f32 (FP.cast .fp32 .ieeeValue plus16)=_
  rw [entries.1]


#axiomsClean observe_original4
end
end VeriTile.Triton.FP.ChunkedLM
