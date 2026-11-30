import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferenceQueryRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.FullRotationWords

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

namespace Query

open local_mla_fa4_hd256_nonabsorb_varlen_fwd.ReferenceQueryRotationCode

theorem evenDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 262144 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (trig : FiniteMemory s "vto_copy_14" 8192) :
    ZeroMemory (evaluate M rows .evenDirect s).val "vmul_13" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 2048 + i / 4096 % 8 * 256 + i % 32 * 2 + 192) % 256 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .evenDirect s).val.mem "vmul_13" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_13" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenDirect

theorem oddCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 262144 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (trig : FiniteMemory s "vto_copy_15" 8192) :
    ZeroMemory (evaluate M rows .oddCross s).val "vmul_14" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 2048 + i / 4096 % 8 * 256 + i % 32 * 2 + 193) % 256 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .oddCross s).val.mem "vmul_14" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_14" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddCross

theorem oddDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 262144 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (trig : FiniteMemory s "vto_copy_14" 8192) :
    ZeroMemory (evaluate M rows .oddDirect s).val "vmul_15" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 2048 + i / 4096 % 8 * 256 + i % 32 * 2 + 193) % 256 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .oddDirect s).val.mem "vmul_15" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_15" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean oddDirect

theorem evenCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (projected : MemoryAs s "vmm_1" 262144 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (trig : FiniteMemory s "vto_copy_15" 8192) :
    ZeroMemory (evaluate M rows .evenCross s).val "vmul_16" 32768 := by
  intro i inside
  have inactive : ¬ ((i / 32 % 128 * 2048 + i / 4096 % 8 * 256 + i % 32 * 2 + 192) % 256 = 0) := by omega
  obtain ⟨_, angle, sign, magnitude, decoded⟩ := trig (i / 32 % 128 * 64 + i % 32) (by omega)
  change ∃ sign : Bool, (evaluate M rows .evenCross s).val.mem "vmul_16" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vmul_16" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [projected _ (by omega), angle]
  simp only [read_bf, decide_eq_false inactive]
  obtain ⟨outSign, result⟩ := (ZeroWords.mul_finite zero decoded).2
  exact ⟨outSign, congrArg bf result⟩

#axiomsClean evenCross

theorem even (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 32768 ≤ rows)
    (left : ZeroMemory s "vmul_13" 32768) (right : ZeroMemory s "vmul_14" 32768) :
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
    (left : ZeroMemory s "vmul_15" 32768) (right : ZeroMemory s "vmul_16" 32768) :
    ZeroMemory (evaluate M rows .odd s).val "vadd_4" 32768 := by
  intro i inside
  have address : i / 4096 % 8 * 4096 + i / 32 % 128 * 32 + i % 32 = i := by omega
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
  obtain ⟨sign, result⟩ := ZeroWords.add ⟨ls, rfl⟩ ⟨rs, rfl⟩
  exact ⟨sign, congrArg bf result⟩

#axiomsClean odd

theorem pack (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 65536 ≤ rows)
    (even : ZeroMemory s "vsub_4" 32768) (odd : ZeroMemory s "vadd_4" 32768) :
    ZeroMemory (evaluate M rows .pack s).val "vcat_4" 65536 := by
  intro i inside
  have low : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + i % 32 < 32768 := by omega
  have high : i / 8192 % 8 * 4096 + i / 64 % 128 * 32 + (i % 64 - 32) % 32 < 32768 := by omega
  change ∃ sign : Bool, (evaluate M rows .pack s).val.mem "vcat_4" i = bf (FP.Value.zero .bf16 sign)
  simp only [evaluate]
  rw [dense_at rows "vcat_4" _ _ i (inside.trans_le fits)]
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

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.FullRotationWords
