import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceQueryRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FullRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open FiniteAngleCast (FiniteMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem zero : local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩

namespace Query

open ReferenceQueryRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 73728 ≤ rows)
    (projected : MemoryAs s "vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_14" 18432) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_13" 73728 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 1536 + i / 9216 % 8 * 192 + i % 32 * 2 + 128) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .evenDirect s).val.mem "vmul_13" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_13" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 73728 ≤ rows)
    (projected : MemoryAs s "vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_15" 18432) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_14" 73728 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 1536 + i / 9216 % 8 * 192 + i % 32 * 2 + 129) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .oddCross s).val.mem "vmul_14" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_14" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 73728 ≤ rows)
    (projected : MemoryAs s "vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_14" 18432) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_15" 73728 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 1536 + i / 9216 % 8 * 192 + i % 32 * 2 + 129) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .oddDirect s).val.mem "vmul_15" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_15" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 73728 ≤ rows)
    (projected : MemoryAs s "vmm_1" 442368 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_15" 18432) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_16" 73728 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 1536 + i / 9216 % 8 * 192 + i % 32 * 2 + 128) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .evenCross s).val.mem "vmul_16" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_16" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 73728 ≤ rows)
    (left : ZeroMemory s "vmul_13" 73728) (right : ZeroMemory s "vmul_14" 73728) :
    ZeroMemory (evaluate M rows .even s).val "vsub_13" 73728 := by
  intro i inside
  have address : i / 9216 % 8 * 9216 + i / 32 % 288 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  change ∃ sign : Bool, (evaluate M rows .even s).val.mem "vsub_13" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vsub_13" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.subtract ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean even

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 73728 ≤ rows)
    (left : ZeroMemory s "vmul_15" 73728) (right : ZeroMemory s "vmul_16" 73728) :
    ZeroMemory (evaluate M rows .odd s).val "vadd_4" 73728 := by
  intro i inside
  have address : i / 9216 % 8 * 9216 + i / 32 % 288 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  change ∃ sign : Bool, (evaluate M rows .odd s).val.mem "vadd_4" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vadd_4" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.add ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 147456 ≤ rows)
    (even : ZeroMemory s "vsub_13" 73728) (odd : ZeroMemory s "vadd_4" 73728) :
    ZeroMemory (evaluate M rows .pack s).val "vcat_5" 147456 := by
  intro i inside
  have low : i / 18432 % 8 * 9216 + i / 64 % 288 * 32 + i % 32 < 73728 := by omega
  have high : i / 18432 % 8 * 9216 + i / 64 % 288 * 32 + (i % 64 - 32) % 32 < 73728 := by omega
  change ∃ sign : Bool, (evaluate M rows .pack s).val.mem "vcat_5" i = bf (FP.Value.zero .bf16 sign)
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

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 9216 ≤ rows)
    (projected : MemoryAs s "vmm_2" 165888 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_14" 18432) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_17" 9216 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 576 + i % 32 * 2 + 512) % 576 < 512) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_17" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 9216 ≤ rows)
    (projected : MemoryAs s "vmm_2" 165888 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_15" 18432) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_18" 9216 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 576 + i % 32 * 2 + 513) % 576 < 512) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_18" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 9216 ≤ rows)
    (projected : MemoryAs s "vmm_2" 165888 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_14" 18432) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_19" 9216 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 576 + i % 32 * 2 + 513) % 576 < 512) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_19" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 9216 ≤ rows)
    (projected : MemoryAs s "vmm_2" 165888 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_15" 18432) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_20" 9216 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 288 * 576 + i % 32 * 2 + 512) % 576 < 512) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 288 * 64 + i % 32) (by omega)
  simp only [evaluate]
  rw [dense_at rows "vmul_20" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 9216 ≤ rows)
    (left : ZeroMemory s "vmul_17" 9216) (right : ZeroMemory s "vmul_18" 9216) :
    ZeroMemory (evaluate M rows .even s).val "vsub_14" 9216 := by
  intro i inside
  have address : i / 32 % 288 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  simp only [evaluate]
  rw [dense_at rows "vsub_14" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.subtract ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean even

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 9216 ≤ rows)
    (left : ZeroMemory s "vmul_19" 9216) (right : ZeroMemory s "vmul_20" 9216) :
    ZeroMemory (evaluate M rows .odd s).val "vadd_5" 9216 := by
  intro i inside
  have address : i / 32 % 288 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  simp only [evaluate]
  rw [dense_at rows "vadd_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, lword, rword]
  simp only [read_bf]
  obtain ⟨sign, result⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.add ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 18432 ≤ rows)
    (even : ZeroMemory s "vsub_14" 9216) (odd : ZeroMemory s "vadd_5" 9216) :
    ZeroMemory (evaluate M rows .pack s).val "vcat_6" 18432 := by
  intro i inside
  have low : i / 64 % 288 * 32 + i % 32 < 9216 := by omega
  have high : i / 64 % 288 * 32 + (i % 64 - 32) % 32 < 9216 := by omega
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FullRotationWords
