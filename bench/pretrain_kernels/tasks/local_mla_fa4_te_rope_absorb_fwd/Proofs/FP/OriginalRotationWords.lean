import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open OriginalRotationCode

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

private abbrev one16 := FP.cast .bf16 .ieeeValue one32

private theorem times_one : FP.mul .ieeeValue plus16 one16 = plus16 := by decide +kernel
private theorem times_zero : FP.mul .ieeeValue plus16 plus16 = plus16 := by decide +kernel
private theorem subtract_zero : FP.sub .ieeeValue plus16 plus16 = plus16 := by decide +kernel
private theorem add_zero : FP.add .ieeeValue plus16 plus16 = plus16 := by decide +kernel

theorem QueryEvenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (trig : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    MemoryAs (QueryEvenDirect.evaluate M rows s).val "vmul_17" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 32768 % 2 * 196608 + i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 128 = i * 2 + 128 := by omega
  have unused : ¬ ((i * 2 + 128) % 192 = 0) := by omega
  simp only [QueryEvenDirect.evaluate]
  rw [dense_at rows "vmul_17" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 one16) = bf plus16
  exact congrArg bf times_one

#axiomsClean QueryEvenDirect

theorem QueryOddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (trig : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    MemoryAs (QueryOddCross.evaluate M rows s).val "vmul_18" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 32768 % 2 * 196608 + i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 129 = i * 2 + 129 := by omega
  have unused : ¬ ((i * 2 + 129) % 192 = 0) := by omega
  simp only [QueryOddCross.evaluate]
  rw [dense_at rows "vmul_18" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf times_zero

#axiomsClean QueryOddCross

theorem QueryOddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (trig : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    MemoryAs (QueryOddDirect.evaluate M rows s).val "vmul_19" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 32768 % 2 * 196608 + i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 129 = i * 2 + 129 := by omega
  have unused : ¬ ((i * 2 + 129) % 192 = 0) := by omega
  simp only [QueryOddDirect.evaluate]
  rw [dense_at rows "vmul_19" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 one16) = bf plus16
  exact congrArg bf times_one

#axiomsClean QueryOddDirect

theorem QueryEvenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (trig : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    MemoryAs (QueryEvenCross.evaluate M rows s).val "vmul_20" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 32768 % 2 * 196608 + i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 128 = i * 2 + 128 := by omega
  have unused : ¬ ((i * 2 + 128) % 192 = 0) := by omega
  simp only [QueryEvenCross.evaluate]
  rw [dense_at rows "vmul_20" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, token, input _ (by omega), trig i lane, read_bf, read_bf]
  rw [decide_eq_false unused]
  change bf (FP.mul .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf times_zero

#axiomsClean QueryEvenCross

theorem QuerySubtract (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : MemoryAs s "vmul_17" 32 (fun _ => bf plus16))
    (right : MemoryAs s "vmul_18" 32 (fun _ => bf plus16)) :
    MemoryAs (QuerySubtract.evaluate M rows s).val "vsub" 32 (fun _ => bf plus16) := by
  intro i inside
  have address : i / 32768 % 2 * 32768 + i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  simp only [QuerySubtract.evaluate]
  rw [dense_at rows "vsub" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, left i inside, right i inside, read_bf]
  change bf (FP.sub .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf subtract_zero

#axiomsClean QuerySubtract

theorem QueryAdd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : MemoryAs s "vmul_19" 32 (fun _ => bf plus16))
    (right : MemoryAs s "vmul_20" 32 (fun _ => bf plus16)) :
    MemoryAs (QueryAdd.evaluate M rows s).val "vadd_4" 32 (fun _ => bf plus16) := by
  intro i inside
  have address : i / 32768 % 2 * 32768 + i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  simp only [QueryAdd.evaluate]
  rw [dense_at rows "vadd_4" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, left i inside, right i inside, read_bf]
  change bf (FP.add .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf add_zero

#axiomsClean QueryAdd

theorem QueryPack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (even : MemoryAs s "vsub" 32 (fun _ => bf plus16))
    (odd : MemoryAs s "vadd_4" 32 (fun _ => bf plus16)) :
    MemoryAs (QueryPack.evaluate M rows s).val "vcat_2" 64 (fun _ => bf plus16) := by
  intro i inside
  have low : i / 65536 % 2 * 32768 + i / 8192 % 8 * 8192 + i / 64 % 128 * 64 / 2 + (i % 64 - 0) % 32 < 32 := by
    omega
  have high : i / 65536 % 2 * 32768 + i / 8192 % 8 * 8192 + i / 64 % 128 * 64 / 2 + (i % 64 - 32) % 32 < 32 := by
    omega
  simp only [QueryPack.evaluate]
  rw [dense_at rows "vcat_2" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  split
  · rw [even _ (by omega), read_bf]
    rfl
  · rw [odd _ (by omega), read_bf]
    rfl

#axiomsClean QueryPack

theorem KeyEvenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : MemoryAs s "vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512)))))
    (trig : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    MemoryAs (KeyEvenDirect.evaluate M rows s).val "vmul_21" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 73728 + i / 32 % 128 * 576 + i % 32 * 2 + 512 = i * 2 + 512 := by omega
  have unused : ¬ ((i * 2 + 512) % 576 < 512) := by omega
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
    (input : MemoryAs s "vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512)))))
    (trig : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    MemoryAs (KeyOddCross.evaluate M rows s).val "vmul_22" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 73728 + i / 32 % 128 * 576 + i % 32 * 2 + 513 = i * 2 + 513 := by omega
  have unused : ¬ ((i * 2 + 513) % 576 < 512) := by omega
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
    (input : MemoryAs s "vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512)))))
    (trig : MemoryAs s "vto_copy_17" 64 (fun _ => bf one16)) :
    MemoryAs (KeyOddDirect.evaluate M rows s).val "vmul_23" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 73728 + i / 32 % 128 * 576 + i % 32 * 2 + 513 = i * 2 + 513 := by omega
  have unused : ¬ ((i * 2 + 513) % 576 < 512) := by omega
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
    (input : MemoryAs s "vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512)))))
    (trig : MemoryAs s "vto_copy_18" 64 (fun _ => bf plus16)) :
    MemoryAs (KeyEvenCross.evaluate M rows s).val "vmul_24" 32 (fun _ => bf plus16) := by
  intro i inside
  have lane : i < 64 := by omega
  have token : i / 32 % 128 * 64 + i % 32 = i := by omega
  have address : i / 4096 % 2 * 73728 + i / 32 % 128 * 576 + i % 32 * 2 + 512 = i * 2 + 512 := by omega
  have unused : ¬ ((i * 2 + 512) % 576 < 512) := by omega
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

theorem KeySubtract (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : MemoryAs s "vmul_21" 32 (fun _ => bf plus16))
    (right : MemoryAs s "vmul_22" 32 (fun _ => bf plus16)) :
    MemoryAs (KeySubtract.evaluate M rows s).val "vsub_1" 32 (fun _ => bf plus16) := by
  intro i inside
  have address : i / 4096 % 2 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  simp only [KeySubtract.evaluate]
  rw [dense_at rows "vsub_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, left i inside, right i inside, read_bf]
  change bf (FP.sub .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf subtract_zero

#axiomsClean KeySubtract

theorem KeyAdd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : MemoryAs s "vmul_23" 32 (fun _ => bf plus16))
    (right : MemoryAs s "vmul_24" 32 (fun _ => bf plus16)) :
    MemoryAs (KeyAdd.evaluate M rows s).val "vadd_5" 32 (fun _ => bf plus16) := by
  intro i inside
  have address : i / 4096 % 2 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  simp only [KeyAdd.evaluate]
  rw [dense_at rows "vadd_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, left i inside, right i inside, read_bf]
  change bf (FP.add .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf add_zero

#axiomsClean KeyAdd

theorem KeyPack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (even : MemoryAs s "vsub_1" 32 (fun _ => bf plus16))
    (odd : MemoryAs s "vadd_5" 32 (fun _ => bf plus16)) :
    MemoryAs (KeyPack.evaluate M rows s).val "vcat_3" 64 (fun _ => bf plus16) := by
  intro i inside
  have low : i / 8192 % 2 * 4096 + i / 64 % 128 * 64 / 2 + (i % 64 - 0) % 32 < 32 := by
    omega
  have high : i / 8192 % 2 * 4096 + i / 64 % 128 * 64 / 2 + (i % 64 - 32) % 32 < 32 := by
    omega
  simp only [KeyPack.evaluate]
  rw [dense_at rows "vcat_3" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  split
  · rw [even _ (by omega), read_bf]
    rfl
  · rw [odd _ (by omega), read_bf]
    rfl

#axiomsClean KeyPack

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalRotationWords
