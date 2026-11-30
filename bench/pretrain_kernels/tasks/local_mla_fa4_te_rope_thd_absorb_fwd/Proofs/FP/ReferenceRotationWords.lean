import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceQueryRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem zero : ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩


namespace Query

open ReferenceQueryRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_17" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have head : i / 4096 % 8 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 128) % 192 = 0) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_17" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_18" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have head : i / 4096 % 8 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 129) % 192 = 0) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_18" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_19" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have head : i / 4096 % 8 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 129) % 192 = 0) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_19" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_1" 192 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_20" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have head : i / 4096 % 8 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 128) % 192 = 0) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_20" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row, head]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : ZeroMemory s "vmul_17" 32) (right : ZeroMemory s "vmul_18" 32) :
    ZeroMemory (evaluate M rows .even s).val "vsub_4" 32 := by
  intro i inside
  have address : i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  simp only [evaluate]
  rw [dense_at rows "vsub_4" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := ZeroWords.subtract ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean even

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : ZeroMemory s "vmul_19" 32) (right : ZeroMemory s "vmul_20" 32) :
    ZeroMemory (evaluate M rows .odd s).val "vadd_5" 32 := by
  intro i inside
  have address : i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  simp only [evaluate]
  rw [dense_at rows "vadd_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := ZeroWords.add ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (even : ZeroMemory s "vsub_4" 32) (odd : ZeroMemory s "vadd_5" 32) :
    ZeroMemory (evaluate M rows .pack s).val "vcat_5" 64 := by
  intro i inside
  have low : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + i % 32 < 32 := by omega
  have high : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + (i % 64 - 32) % 32 < 32 := by omega
  simp only [evaluate]
  rw [dense_at rows "vcat_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  split
  · obtain ⟨sign, word⟩ := even _ low
    exact ⟨sign, by rw [word, read_bf]; rfl⟩
  · obtain ⟨sign, word⟩ := odd _ high
    exact ⟨sign, by rw [word, read_bf]; rfl⟩

#axiomsClean pack

end Query


namespace Key

open ReferenceKeyRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_21" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 512) % 576 < 512) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_21" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_22" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 513) % 576 < 512) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_23" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 513) % 576 < 512) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_23" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_2" 576 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_24" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 512) % 576 < 512) := by omega
  have lane : i % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨sgn, magnitude, decoded⟩ := finite (i % 32) lane
  simp only [evaluate]
  rw [dense_at rows "vmul_24" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨sign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : ZeroMemory s "vmul_21" 32) (right : ZeroMemory s "vmul_22" 32) :
    ZeroMemory (evaluate M rows .even s).val "vsub_5" 32 := by
  intro i inside
  have address : i / 32 % 128 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  simp only [evaluate]
  rw [dense_at rows "vsub_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := ZeroWords.subtract ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean even

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (left : ZeroMemory s "vmul_23" 32) (right : ZeroMemory s "vmul_24" 32) :
    ZeroMemory (evaluate M rows .odd s).val "vadd_6" 32 := by
  intro i inside
  have address : i / 32 % 128 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  simp only [evaluate]
  rw [dense_at rows "vadd_6" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := ZeroWords.add ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (even : ZeroMemory s "vsub_5" 32) (odd : ZeroMemory s "vadd_6" 32) :
    ZeroMemory (evaluate M rows .pack s).val "vcat_6" 64 := by
  intro i inside
  have low : i / 64 % 128 * 32 + i % 32 < 32 := by omega
  have high : i / 64 % 128 * 32 + (i % 64 - 32) % 32 < 32 := by omega
  simp only [evaluate]
  rw [dense_at rows "vcat_6" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  split
  · obtain ⟨sign, word⟩ := even _ low
    exact ⟨sign, by rw [word, read_bf]; rfl⟩
  · obtain ⟨sign, word⟩ := odd _ high
    exact ⟨sign, by rw [word, read_bf]; rfl⟩

#axiomsClean pack

end Key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceRotationWords
