import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open ReferenceRotationCode

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

private abbrev one16 := FP.cast .bf16 .ieeeValue one32

private theorem times_one : FP.mul .ieeeValue plus16 one16 = plus16 := by decide +kernel
private theorem times_zero : FP.mul .ieeeValue plus16 plus16 = plus16 := by decide +kernel

theorem KeyEvenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (trig : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    MemoryAs (KeyEvenDirect.evaluate M rows s).val "vmul_21" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 40960 + i / 32 % 128 * 320 + i % 32 * 2 + 256 = i * 2 + 256 := by omega
  have unused : ¬ ((i * 2 + 256) % 320 < 256) := by omega
  simp only [KeyEvenDirect.evaluate]
  rw [dense_at rows "vmul_21" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 one16) = bf plus16
  exact congrArg bf times_one

#axiomsClean KeyEvenDirect

theorem KeyOddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (trig : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    MemoryAs (KeyOddCross.evaluate M rows s).val "vmul_22" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 40960 + i / 32 % 128 * 320 + i % 32 * 2 + 257 = i * 2 + 257 := by omega
  have unused : ¬ ((i * 2 + 257) % 320 < 256) := by omega
  simp only [KeyOddCross.evaluate]
  rw [dense_at rows "vmul_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf times_zero

#axiomsClean KeyOddCross

theorem KeyOddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (trig : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    MemoryAs (KeyOddDirect.evaluate M rows s).val "vmul_23" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 40960 + i / 32 % 128 * 320 + i % 32 * 2 + 257 = i * 2 + 257 := by omega
  have unused : ¬ ((i * 2 + 257) % 320 < 256) := by omega
  simp only [KeyOddDirect.evaluate]
  rw [dense_at rows "vmul_23" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 one16) = bf plus16
  exact congrArg bf times_one

#axiomsClean KeyOddDirect

theorem KeyEvenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_2" 81920 (fun j => bf (initialLatent (decide (j % 320 < 256)))))
    (trig : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    MemoryAs (KeyEvenCross.evaluate M rows s).val "vmul_24" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 40960 + i / 32 % 128 * 320 + i % 32 * 2 + 256 = i * 2 + 256 := by omega
  have unused : ¬ ((i * 2 + 256) % 320 < 256) := by omega
  simp only [KeyEvenCross.evaluate]
  rw [dense_at rows "vmul_24" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf times_zero

#axiomsClean KeyEvenCross

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.ReferenceRotationWords
