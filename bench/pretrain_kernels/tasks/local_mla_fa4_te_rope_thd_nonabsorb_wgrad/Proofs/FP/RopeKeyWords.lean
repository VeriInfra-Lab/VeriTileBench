import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQueryRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeKeyWords

open VeriTile Triton FP.Structural
open local_mla_fa4_te_rope_thd_absorb_fwd
open CandidateRotationWords (ZeroMemory alternating)
open VeriTile.Triton.FP.PermutePair (Word store16 plus16 minus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model bf read_bf headLane initialLatent canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (cast_same)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem alternating_zero (i : Nat) : ZeroWords.IsZero (alternating i) := by
  unfold alternating
  split
  · exact ⟨Bool.true, by decide +kernel⟩
  · exact ⟨Bool.false, by decide +kernel⟩

namespace Key

open local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotationCode

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (negate : (model M).unary none (.neg .bf16) (store16 plus16) = store16 minus16)
    (input : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    MemoryAs (evaluate M rows .odd s).val "candidate_vneg_1" 4096 (fun _ => bf minus16) := by
  intro i inside
  have off : ¬ ((i / 32 % 128 * 320 + i % 32 * 2 + 257) % 320 < 256) := by omega
  simp only [evaluate]
  rw [dense_at rows "candidate_vneg_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input _ (by omega), read_bf, decide_eq_false off, cast_same]
  exact congrArg (Cell.mk .bf16) negate

theorem exchange (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 8192 ≤ rows)
    (negative : MemoryAs s "candidate_vneg_1" 4096 (fun _ => bf minus16))
    (positive : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))) :
    MemoryAs (evaluate M rows .exchange s).val "candidate_vstack_1" 8192 (fun i => bf (alternating i)) := by
  intro i inside
  have off : ¬ ((i / 64 % 128 * 320 + i / 2 % 32 * 2 + 256) % 320 < 256) := by omega
  have oddFit : i / 64 % 128 * 32 + i / 2 % 32 < 4096 := by omega
  simp only [evaluate]
  rw [dense_at rows "candidate_vstack_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  unfold alternating
  by_cases evenLane : i % 2 = 0
  · have first : i % 2 < 1 := by omega
    rw [if_pos evenLane, negative _ oddFit, read_bf, if_pos first]
    rfl
  · have second : ¬ i % 2 < 1 := by omega
    rw [if_neg evenLane, positive _ (by omega), read_bf, decide_eq_false off, if_neg second]
    rfl

theorem direct (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 8192 ≤ rows)
    (projected : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "candidate_vto_copy_26" 8192 (fun i => bf (w i)))
    (finite : ∀ i < 8192, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .direct s).val "candidate_vmul_21" 8192 := by
  intro i inside
  have off : ¬ ((i / 64 % 128 * 320 + i % 64 + 256) % 320 < 256) := by omega
  have lane : i / 64 % 128 * 64 + i % 64 < 8192 := by omega
  obtain ⟨sign, magnitude, decoded⟩ := finite (i / 64 % 128 * 64 + i % 64) lane
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_21" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), trig _ lane]
  simp only [read_bf, decide_eq_false off]
  have positiveZero : ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite positiveZero decoded).2
  exact ⟨sign, congrArg bf result⟩

theorem cross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 8192 ≤ rows)
    (rotated : MemoryAs s "candidate_vstack_1" 8192 (fun i => bf (alternating i)))
    (w : Nat → FP.Value .bf16) (trig : MemoryAs s "candidate_vto_copy_27" 8192 (fun i => bf (w i)))
    (finite : ∀ i < 8192, ∃ sign magnitude, (w i).decode = .finite sign magnitude) :
    ZeroMemory (evaluate M rows .cross s).val "candidate_vmul_22" 8192 := by
  intro i inside
  have lane : i / 64 % 128 * 64 + i % 64 < 8192 := by omega
  have index : i / 64 % 128 * 64 + (i / 64 % 128 * 64 + i % 64) / 2 % 32 * 2 + (i / 64 % 128 * 64 + i % 64) % 2 < 8192 := by omega
  obtain ⟨sign, magnitude, decoded⟩ := finite (i / 64 % 128 * 64 + i % 64) lane
  simp only [evaluate]
  rw [dense_at rows "candidate_vmul_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [rotated _ index, trig _ lane]
  simp only [read_bf]
  have rotateZero : ZeroWords.IsZero (alternating (i / 64 % 128 * 64 + (i / 64 % 128 * 64 + i % 64) / 2 % 32 * 2 + (i / 64 % 128 * 64 + i % 64) % 2)) := alternating_zero _
  obtain ⟨sign, result⟩ := (ZeroWords.mul_finite rotateZero decoded).2
  exact ⟨sign, congrArg bf result⟩

theorem sum (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 8192 ≤ rows)
    (directZero : ZeroMemory s "candidate_vmul_21" 8192)
    (crossZero : ZeroMemory s "candidate_vmul_22" 8192) :
    ZeroMemory (evaluate M rows .sum s).val "candidate_vadd_6" 8192 := by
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
  obtain ⟨sign, result⟩ := ZeroWords.add ⟨leftSign, rfl⟩ ⟨rightSign, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd
#axiomsClean exchange
#axiomsClean direct
#axiomsClean cross
#axiomsClean sum

end Key

#axiomsClean alternating_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.RopeKeyWords
