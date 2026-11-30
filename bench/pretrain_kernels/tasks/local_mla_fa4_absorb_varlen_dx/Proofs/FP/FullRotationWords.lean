import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceQueryRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceKeyRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf headLane initialLatent read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd
open CandidateRotationWords (ZeroMemory)
open FiniteAngleCast (FiniteMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem zero : ZeroWords.IsZero plus16 := ⟨Bool.false, by decide +kernel⟩

namespace Query

open ReferenceQueryRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_17" 8192) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_17" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 128) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .evenDirect s).val.mem "vmul_17" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_17" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_18" 8192) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_18" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 129) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .oddCross s).val.mem "vmul_18" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_18" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_17" 8192) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_19" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 129) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .oddDirect s).val.mem "vmul_19" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_19" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (trig : FiniteMemory s "vto_copy_18" 8192) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_20" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 1536 + i / 4096 % 8 * 192 + i % 32 * 2 + 128) % 192 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .evenCross s).val.mem "vmul_20" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_20" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (left : ZeroMemory s "vmul_17" 32768) (right : ZeroMemory s "vmul_18" 32768) :
    ZeroMemory (evaluate M rows .even s).val "vsub_4" 32768 := by
  intro i inside
  have address : i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  change ∃ sign : Bool, (evaluate M rows .even s).val.mem "vsub_4" i = bf (FP.Value.zero .bf16 sign)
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

theorem odd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (left : ZeroMemory s "vmul_19" 32768) (right : ZeroMemory s "vmul_20" 32768) :
    ZeroMemory (evaluate M rows .odd s).val "vadd_5" 32768 := by
  intro i inside
  have address : i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
  obtain ⟨ls, lword⟩ := left i inside
  obtain ⟨rs, rword⟩ := right i inside
  change ∃ sign : Bool, (evaluate M rows .odd s).val.mem "vadd_5" i = bf (FP.Value.zero .bf16 sign)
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

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 65536 ≤ rows)
    (even : ZeroMemory s "vsub_4" 32768) (odd : ZeroMemory s "vadd_5" 32768) :
    ZeroMemory (evaluate M rows .pack s).val "vcat_5" 65536 := by
  intro i inside
  have low : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + i % 32 < 32768 := by omega
  have high : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + (i % 64 - 32) % 32 < 32768 := by omega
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

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (projected : MemoryAs s "vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_17" 8192) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_21" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 576 + i % 32 * 2 + 512) % 576 < 512) := by omega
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
    (projected : MemoryAs s "vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_18" 8192) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_22" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 576 + i % 32 * 2 + 513) % 576 < 512) := by omega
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
    (projected : MemoryAs s "vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_17" 8192) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_23" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 576 + i % 32 * 2 + 513) % 576 < 512) := by omega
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
    (projected : MemoryAs s "vmm_2" 73728 (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (trig : FiniteMemory s "vto_copy_18" 8192) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_24" 4096 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 576 + i % 32 * 2 + 512) % 576 < 512) := by omega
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FullRotationWords
