import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OverflowRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original55ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original58SoftmaxWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalLogitWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32 softmaxValue)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev scoreAddress (i : Nat) :=
  i / 131072 % 2 * 131072 + i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

theorem scale (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vbmm" 0 = bf positiveInf16) :
    (runOriginal55 M rows s).val.mem "vmul_19" 0 = bf positiveInf16 := by
  simp only [runOriginal55]
  rw [dense_at rows "vmul_19" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input, read_bf, (mapped_literals M _).2.2.2.2.2.2.2.1]
  exact congrArg bf attention_scores.2.2.1

theorem add_mask (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vmul_19" 0 = bf positiveInf16)
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))) :
    (runOriginal56 M rows s).val.mem "vadd_6" 0 = bf positiveInf16 := by
  simp only [runOriginal56]
  rw [dense_at rows "vadd_6" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change bf (FP.add .ieeeValue ((s.mem "vmul_19" 0).read .bf16).bf
    ((s.mem "vmasked_fill" 0).read .bf16).bf) = _
  rw [input, mask 0 (by decide), read_bf, read_bf]
  exact congrArg bf (inf_mask 0)

theorem widened_words (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows) :
    ∀ i < 128, ∃ x, (runOriginal57 M rows s).val.mem "vto_copy_20" i = fp x := by
  intro i inside
  simp only [runOriginal57]
  rw [dense_at rows "vto_copy_20" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  exact ⟨_, rfl⟩

theorem widened_peak (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (input : s.mem "vadd_6" 0 = bf positiveInf16) :
    (runOriginal57 M rows s).val.mem "vto_copy_20" 0 = fp positiveInfinity := by
  simp only [runOriginal57]
  rw [dense_at rows "vto_copy_20" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change fp (FP.cast .fp32 .ieeeValue ((s.mem "vadd_6" 0).read .bf16).bf) = _
  rw [input, read_bf]
  exact congrArg fp inf_widen

theorem softmax (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (words : ∀ i < 128, ∃ x, s.mem "vto_copy_20" i = fp x)
    (peak : s.mem "vto_copy_20" 0 = fp positiveInfinity) :
    MemoryAs (runOriginal58 (witnessRest rest) rows s).val "vsoftmax" 128 (fun _ => fp nan32) := by
  intro i inside
  let row : Fin rows := ⟨i, inside.trans_le fits⟩
  let lane : Fin 128 := ⟨i, inside⟩
  let src : Values Word .real [rows,128] := fun t =>
    (s.mem "vto_copy_20" (t.1.val / 131072 % 2 * 131072 + t.1.val / 16384 % 8 * 16384 +
      t.1.val / 128 % 128 * 128 + t.2.1.val % 128)).read .real
  let logits (j : Fin 128) := ((s.mem "vto_copy_20" j.val).read .real).f32
  have loads (j : Fin 128) : src (row, j, PUnit.unit) = store32 (logits j) := by
    have addr : i / 131072 % 2 * 131072 + i / 16384 % 8 * 16384 +
        i / 128 % 128 * 128 + j.val % 128 = j.val := by
      have laneFit := j.isLt
      omega
    obtain ⟨x, mem⟩ := words j.val j.isLt
    change (s.mem "vto_copy_20" (i / 131072 % 2 * 131072 + i / 16384 % 8 * 16384 +
      i / 128 % 128 * 128 + j.val % 128)).read .real = store32 (logits j)
    rw [addr]
    simp only [logits, mem, read_fp]
    rfl
  have overflow : logits 0 = positiveInfinity := by
    change ((s.mem "vto_copy_20" 0).read .real).f32 = _
    rw [peak, read_fp]
    rfl
  simp only [runOriginal58]
  rw [dense_at rows "vsoftmax" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "vto_copy_20" (scoreAddress i)).read .real)) = _
  have chosen : (s.mem "vto_copy_20" (scoreAddress i)).read .real = src (row, lane, PUnit.unit) := rfl
  rw [chosen, loads lane, OverflowRow.softmax_row rest src row logits lane loads overflow]
  rfl

#axiomsClean scale
#axiomsClean add_mask
#axiomsClean widened_words
#axiomsClean widened_peak
#axiomsClean softmax

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalLogitWords
