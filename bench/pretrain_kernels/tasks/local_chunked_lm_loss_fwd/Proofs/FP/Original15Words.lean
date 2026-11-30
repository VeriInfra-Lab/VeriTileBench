import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original15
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

theorem observe_original15 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ 320) (source : Filled s "vneg" 320 (f32 logVocab)) (second : Filled s "vto_copy" 320 (f32 one32)) :
    Filled (runOriginal15 rest rows s).val "vmul_1" rows (f32 logVocab) := by
  intro i inside
  simp only [runOriginal15]
  rw [PointwiseScratch.dense_at rows "vmul_1" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk]
  have ok : i < 320 := by omega
  rw [source i (inside.trans_le fit),second i ok,read_f32]
  change f32 (FP.mul .ieeeValue logVocab one32)=_
  rw [entries.2.2.2.2.2.2.2]


#axiomsClean observe_original15
end
end VeriTile.Triton.FP.ChunkedLM
