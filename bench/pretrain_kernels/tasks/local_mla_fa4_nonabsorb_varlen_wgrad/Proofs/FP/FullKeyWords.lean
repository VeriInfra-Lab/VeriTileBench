import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceQueryRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullKeyWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd
open CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem zero : ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩

namespace Key

open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceKeyRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (projected : MemoryAs s "vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (trig : FiniteMemory s "vto_copy_17" 8192) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_21" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 320 + i % 32 * 2 + 256) % 320 < 256) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_21" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (projected : MemoryAs s "vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (trig : FiniteMemory s "vto_copy_18" 8192) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_22" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 320 + i % 32 * 2 + 257) % 320 < 256) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (projected : MemoryAs s "vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (trig : FiniteMemory s "vto_copy_17" 8192) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_23" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 320 + i % 32 * 2 + 257) % 320 < 256) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_23" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (projected : MemoryAs s "vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (trig : FiniteMemory s "vto_copy_18" 8192) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_24" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 320 + i % 32 * 2 + 256) % 320 < 256) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_24" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (left : ZeroMemory s "vmul_21" 4096) (right : ZeroMemory s "vmul_22" 4096) :
    ZeroMemory (evaluate M rows .even s).val "vsub_5" 4096 := by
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

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (left : ZeroMemory s "vmul_23" 4096) (right : ZeroMemory s "vmul_24" 4096) :
    ZeroMemory (evaluate M rows .odd s).val "vadd_6" 4096 := by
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

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 8192 ≤ rows)
    (even : ZeroMemory s "vsub_5" 4096) (odd : ZeroMemory s "vadd_6" 4096) :
    ZeroMemory (evaluate M rows .pack s).val "vcat_6" 8192 := by
  intro i inside
  have low : i / 64 % 128 * 32 + i % 32 < 4096 := by omega
  have high : i / 64 % 128 * 32 + (i % 64 - 32) % 32 < 4096 := by omega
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullKeyWords
