import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.FirstNaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original59OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original60OutputWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original61OutputWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalValueWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16 minus16 minus64)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem narrow (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vsoftmax" 0 = fp nan32) :
    (runOriginal59 M rows s).val.mem "vto_copy_21" 0 = bf nan16 := by
  simp only [runOriginal59]
  rw [dense_at rows "vto_copy_21" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  norm_num
  rw [input, read_fp]
  change Cell.mk .bf16
    (if (0 : BitVec 64) = minus64 then store16 minus16
      else store16 (FP.cast .bf16 .ieeeValue nan32)) = bf nan16
  rw [if_neg (show (0 : BitVec 64) ≠ minus64 by decide +kernel)]
  exact congrArg bf (by decide +kernel)

theorem value (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : AxesOriginal60 rows cols s)
    (row : 0 < rows) (col : 0 < cols) (colsFit : cols ≤ 128)
    (probability : s.mem "vto_copy_21" 0 = bf nan16)
    (weights : MemoryAs s "vmm_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    (workOriginal60 M rows cols s 0 axes).val.mem "vbmm_1" 0 = bf nan16 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  change (workOriginal60 M rows cols s 0 axes).val.mem "vbmm_1" (outputAddressOriginal60 0 i) = _
  simp only [workOriginal60]
  erw [State.scatter_readback "vbmm_1" (outputAddressOriginal60 0) _ _ i
    (outputInjectiveOriginal60 rows cols 0 colsFit)]
  apply FirstNaNDot.word M
  · norm_num [i]
    rw [probability, read_bf]
  · norm_num [i]
    rw [weights 128 (by decide), read_bf]
    rfl

theorem projection (M : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : AxesOriginal61 rows cols s) (row : 0 < rows) (col : 0 < cols) (colsFit : cols ≤ 512)
    (value : s.mem "vbmm_1" 0 = bf nan16)
    (weights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    (workOriginal61 M 131072 16384 rows cols s axes).val.mem "vmm_4" 0 = bf nan16 := by
  let i : TileIndex [rows,cols] := (⟨0,row⟩,⟨0,col⟩,PUnit.unit)
  change (workOriginal61 M 131072 16384 rows cols s axes).val.mem "vmm_4" (outputAddressOriginal61 i) = _
  simp only [workOriginal61]
  erw [State.scatter_readback "vmm_4" outputAddressOriginal61 _ _ i
    (outputInjectiveOriginal61 rows cols colsFit)]
  apply FirstNaNDot.word M
  · norm_num [i]
    rw [value, read_bf]
  · norm_num [i]
    rw [weights 0 (by decide), read_bf]

#axiomsClean narrow
#axiomsClean value
#axiomsClean projection

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalValueWords
