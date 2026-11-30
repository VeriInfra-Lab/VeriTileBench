import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.TrigPrecision
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OriginalTrigCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleOuter
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalTrigWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp witnessRest canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open OriginalTrigCode

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false

private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile rest)
private abbrev one16 := FP.cast .bf16 .ieeeValue one32

private theorem first_index (i : Nat) (inside : i < 64) :
    i / 64 % 128 * 64 + i % 64 = i := by omega

theorem concat_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : ∀ i < 32, s.mem "vbmm" (i * 128) = fp zero32) :
    MemoryAs (ConcatAngle.evaluate (primitive rest) rows s).val "vcat" 64 (fun _ => fp zero32) := by
  intro i inside
  have left : i % 32 < 32 := Nat.mod_lt _ (by decide)
  have right : (i % 64 - 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  have origin : i / 64 % 128 = 0 := by omega
  simp only [ConcatAngle.evaluate]
  rw [dense_at rows "vcat" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  rw [origin]
  simp only [Nat.add_zero]
  split
  · rw [input _ left, read_fp, AngleWords.cast_same]
    rfl
  · rw [input _ right, read_fp, AngleWords.cast_same]
    rfl

theorem cosine (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "vcat" 64 (fun _ => fp zero32)) :
    MemoryAs (Cosine.evaluate (primitive rest) rows s).val "vcos" 64 (fun _ => fp one32) := by
  intro i inside
  simp only [Cosine.evaluate]
  rw [dense_at rows "vcos" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  rw [first_index i inside, input i inside, read_fp]
  exact congrArg (Cell.mk .real) (AngleWords.cos_at_origin rest none)

theorem cosine_scale (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "vcos" 64 (fun _ => fp one32)) :
    MemoryAs (CosineScale.evaluate (primitive rest) rows s).val "vmul_9" 64 (fun _ => fp one32) := by
  intro i inside
  simp only [CosineScale.evaluate]
  rw [dense_at rows "vmul_9" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  rw [first_index i inside, input i inside, read_fp]
  rw [TrigPrecision.unit_literal (primitive rest)]
  exact congrArg fp (by decide +kernel : FP.mul .ieeeValue one32 one32 = one32)

theorem cosine_cast (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "vmul_9" 64 (fun _ => fp one32)) :
    MemoryAs (CosineCast.evaluate (primitive rest) rows s).val "vto_copy_17" 64 (fun _ => bf one16) := by
  intro i inside
  simp only [CosineCast.evaluate]
  rw [dense_at rows "vto_copy_17" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  rw [first_index i inside, input i inside, read_fp]
  rfl

#axiomsClean cosine
#axiomsClean cosine_scale
#axiomsClean cosine_cast

theorem sine (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "vcat" 64 (fun _ => fp zero32)) :
    MemoryAs (Sine.evaluate (primitive rest) rows s).val "vsin" 64 (fun _ => fp zero32) := by
  intro i inside
  simp only [Sine.evaluate]
  rw [dense_at rows "vsin" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  rw [first_index i inside, input i inside, read_fp]
  exact congrArg (Cell.mk .real) (AngleWords.sin_at_origin rest none)

theorem sine_scale (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "vsin" 64 (fun _ => fp zero32)) :
    MemoryAs (SineScale.evaluate (primitive rest) rows s).val "vmul_10" 64 (fun _ => fp zero32) := by
  intro i inside
  simp only [SineScale.evaluate]
  rw [dense_at rows "vmul_10" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  rw [first_index i inside, input i inside, read_fp]
  rw [TrigPrecision.unit_literal (primitive rest)]
  exact congrArg fp (by decide +kernel : FP.mul .ieeeValue zero32 one32 = zero32)

theorem sine_cast (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "vmul_10" 64 (fun _ => fp zero32)) :
    MemoryAs (SineCast.evaluate (primitive rest) rows s).val "vto_copy_18" 64 (fun _ => bf plus16) := by
  intro i inside
  simp only [SineCast.evaluate]
  rw [dense_at rows "vto_copy_18" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load]
  rw [first_index i inside, input i inside, read_fp]
  exact TrigPrecision.narrow_zero (primitive rest)

#axiomsClean sine
#axiomsClean sine_scale
#axiomsClean sine_cast

#axiomsClean concat_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalTrigWords
