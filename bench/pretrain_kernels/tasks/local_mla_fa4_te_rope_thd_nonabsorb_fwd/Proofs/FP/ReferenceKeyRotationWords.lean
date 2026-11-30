import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceKeyRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem zero : ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩



open ReferenceKeyRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (projected : MemoryAs s "vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_21" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 256) % 320 < 256) := by omega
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
    (projected : MemoryAs s "vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_22" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 257) % 320 < 256) := by omega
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
    (projected : MemoryAs s "vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_17" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_23" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 257) % 320 < 256) := by omega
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
    (projected : MemoryAs s "vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "vto_copy_18" 32 (fun i => bf (w i)))
    (finite : ∀ i < 32, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_24" 32 := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have inactive : ¬ ((i % 32 * 2 + 256) % 320 < 256) := by omega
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

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceKeyRotationWords
