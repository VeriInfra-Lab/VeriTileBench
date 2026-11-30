import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory alternating)
open VeriTile.Triton.FP.PermutePair (Word store16 plus16 minus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model bf read_bf headLane initialLatent canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (cast_same)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem alternating_zero (i : Nat) : VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero (alternating i) := by
  unfold alternating
  split
  · exact ⟨Bool.true, by decide +kernel⟩
  · exact ⟨Bool.false, by decide +kernel⟩


open CandidateKeyRotationCode

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (negate : (model M).unary none (.neg .bf16) (store16 plus16) = store16 minus16)
    (input : MemoryAs s "candidate_vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    MemoryAs (evaluate M rows .odd s).val "candidate_vneg_1" 32 (fun _ => bf minus16) := by
  intro i inside
  have row : i / 32 % 128 = 0 := by omega
  have off : ¬ ((i % 32 * 2 + 257) % 320 < 256) := by omega
  simp only [evaluate]
  rw [dense_at rows "candidate_vneg_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [input _ (by omega), read_bf, decide_eq_false off, cast_same]
  exact congrArg (Cell.mk .bf16) negate

theorem exchange (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (negative : MemoryAs s "candidate_vneg_1" 32 (fun _ => bf minus16))
    (positive : MemoryAs s "candidate_vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    MemoryAs (evaluate M rows .exchange s).val "candidate_vstack_1" 64 (fun i => bf (alternating i)) := by
  intro i inside
  have row : i / 64 % 128 = 0 := by omega
  have off : ¬ ((i / 2 % 32 * 2 + 256) % 320 < 256) := by omega
  have oddFit : i / 2 % 32 < 32 := by omega
  simp only [evaluate]
  rw [dense_at rows "candidate_vstack_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  unfold alternating
  by_cases evenLane : i % 2 = 0
  · have first : i % 2 < 1 := by omega
    rw [if_pos evenLane, negative _ oddFit, read_bf, if_pos first]
    rfl
  · have second : ¬ i % 2 < 1 := by omega
    rw [if_neg evenLane, positive _ (by omega), read_bf, decide_eq_false off, if_neg second]
    rfl

theorem direct (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (projected : MemoryAs s "candidate_vmm_2" 320 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "candidate_vto_copy_26" 64 (fun i => bf (w i)))
    (finite : ∀ i < 64, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .direct s).val "candidate_vmul_21" 64 := by
  intro i inside
  have row : i / 64 % 128 = 0 := by omega
  have off : ¬ ((i % 64 + 256) % 320 < 256) := by omega
  have lane : i % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨sign, magnitude, decoded⟩ := finite (i % 64) lane
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_21" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false off]
  have positiveZero : VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩
  obtain ⟨sign, result⟩ := (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite positiveZero decoded).2
  exact ⟨sign, congrArg bf result⟩

theorem cross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (rotated : MemoryAs s "candidate_vstack_1" 64 (fun i => bf (alternating i)))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "candidate_vto_copy_27" 64 (fun i => bf (w i)))
    (finite : ∀ i < 64, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .cross s).val "candidate_vmul_22" 64 := by
  intro i inside
  have row : i / 64 % 128 = 0 := by omega
  have lane : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have index : (i % 64) / 2 % 32 * 2 + (i % 64) % 2 < 64 := by omega
  obtain ⟨sign, magnitude, decoded⟩ := finite (i % 64) lane
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [rotated _ index, trig _ lane]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite (alternating_zero _) decoded).2
  exact ⟨sign, congrArg bf result⟩

theorem sum (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (directZero : ZeroMemory s "candidate_vmul_21" 64)
    (crossZero : ZeroMemory s "candidate_vmul_22" 64) :
    ZeroMemory (evaluate M rows .sum s).val "candidate_vadd_6" 64 := by
  intro i inside
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  obtain ⟨leftSign, leftWord⟩ := directZero i inside
  obtain ⟨rightSign, rightWord⟩ := crossZero i inside
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_6" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, leftWord, rightWord]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.add ⟨leftSign, rfl⟩ ⟨rightSign, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd
#axiomsClean exchange
#axiomsClean direct
#axiomsClean cross
#axiomsClean sum

#axiomsClean alternating_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotationWords
