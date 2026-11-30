import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.FirstPanel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.PanelSoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstRow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.PanelFirstRow

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (cast_same)


open Pointwise.FirstPanel

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def FirstRow (s : State Word) (r : RegionName) (groups : Nat) (words : Fin 12 → Cell Word) : Prop :=
  ∀ (g : Fin groups) (i : Fin 12), s.mem r (g.val * 144 + i.val) = words i

def weight16 (i : Fin 12) : FP.Value .bf16 :=
  if i.val = 0 then one16 else plus16

def First (s : State Word) (region : RegionName) (word : Cell Word) : Prop :=
  ∀ g : Fin 8, s.mem region (g.val * 144) = word

private theorem group_index (g : Fin 8) :
    g.val * 144 / 144 % 8 * 144 + g.val * 144 / 12 % 12 * 12 +
      g.val * 144 % 12 = g.val * 144 := by
  have fits := g.isLt
  omega

theorem add (rest : Algebra Word) (reuse : Bool) (s : State Word) (rows : Nat) (complete : 1152 ≤ rows)
    (rotary : First s "candidate_vbmm_3" (fp zero32))
    (latent : First s "candidate_vmm_3" (fp scoreWord)) :
    First (At399.evaluate (AngleWords.base rest) rows reuse s).val "candidate_vadd_8" (fp scoreWord) := by
  intro g
  have live := g.isLt
  let i := g.val * 144
  have inside : i < rows := by
    dsimp [i]
    omega
  change (At399.evaluate (AngleWords.base rest) rows reuse s).val.mem "candidate_vadd_8" i = _
  simp only [At399.evaluate]
  erw [dense_at rows "candidate_vadd_8" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, i]
  erw [group_index, rotary g, read_fp, latent g, read_fp]
  change fp (FP.add .ieeeValue zero32 scoreWord) = fp scoreWord
  exact congrArg fp (by decide +kernel)

theorem scale (rest : Algebra Word) (reuse : Bool) (s : State Word) (rows : Nat) (complete : 1152 ≤ rows)
    (input : First s "candidate_vadd_8" (fp scoreWord)) :
    First (At404.evaluate (AngleWords.base rest) rows reuse s).val "candidate_vmul_23" (fp FP.NonAbsorbWideScore.scaledScore) := by
  intro g
  have live := g.isLt
  let i := g.val * 144
  have inside : i < rows := by
    dsimp [i]
    omega
  change (At404.evaluate (AngleWords.base rest) rows reuse s).val.mem "candidate_vmul_23" i = _
  simp only [At404.evaluate]
  erw [dense_at rows "candidate_vmul_23" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, i]
  erw [group_index, input g, read_fp, (mapped_literals (AngleWords.base rest) _).2.2.2.2.2.2.2.1]
  rfl

theorem mask (rest : Algebra Word) (reuse : Bool) (s : State Word) (rows : Nat) (complete : 1152 ≤ rows)
    (off : ∀ j : Fin 12, s.mem "candidate_vgt" j.val = predicate (decide (j.val ≠ 0)))
    (scores : First s "candidate_vmul_23" (fp FP.NonAbsorbWideScore.scaledScore)) :
    FirstRow (At421.evaluate (AngleWords.base rest) rows reuse s).val "candidate_vmasked_fill" 8
      (fun j => fp (PanelSoftmaxWords.wideFirstRow j)) := by
  intro g j
  let offset := g.val * 144 + j.val
  have gs := g.isLt
  have js := j.isLt
  have inside : offset < rows := by
    dsimp [offset]
    omega
  have gh : offset / 144 % 8 = g.val := by
    dsimp [offset]
    omega
  have qh : offset / 12 % 12 = 0 := by
    dsimp [offset]
    omega
  have kh : offset % 12 = j.val := by
    dsimp [offset]
    omega
  change (At421.evaluate (AngleWords.base rest) rows reuse s).val.mem "candidate_vmasked_fill" offset = _
  simp only [At421.evaluate]
  erw [dense_at rows "candidate_vmasked_fill" _ _ offset inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, gh, qh, kh, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  erw [off j, read_predicate]
  by_cases first : j.val = 0
  · simp only [first, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
    erw [scores g, read_fp]
    simp [PanelSoftmaxWords.wideFirstRow, first, cast_same]
    rfl
  · have negative : (model (AngleWords.base rest)).negInf = store32 negativeInfinity := rfl
    simp [PanelSoftmaxWords.wideFirstRow, first, cast_same, negative]
    rfl

theorem softmax (rest : Algebra Word) (reuse : Bool) (s : State Word) (rows : Nat) (complete : 1152 ≤ rows)
    (input : FirstRow s "candidate_vmasked_fill" 8 (fun j => fp (PanelSoftmaxWords.wideFirstRow j))) :
    FirstRow (At426.evaluate (AngleWords.base rest) rows reuse s).val "candidate_vsoftmax" 8
      (fun j => fp (PanelSoftmaxWords.firstProbability j)) := by
  intro g j
  let offset := g.val * 144 + j.val
  have gs := g.isLt
  have js := j.isLt
  have inside : offset < rows := by
    dsimp [offset]
    omega
  have group : offset / 144 % 8 = g.val := by
    dsimp [offset]
    omega
  have query : offset / 12 % 12 = 0 := by
    dsimp [offset]
    omega
  have key : offset % 12 = j.val := by
    dsimp [offset]
    omega
  let row : Fin rows := ⟨offset, inside⟩
  let src : Values Word .real [rows,12] := fun t => (s.mem "candidate_vmasked_fill"
    (t.1.val / 144 % 8 * 144 + t.1.val / 12 % 12 * 12 + t.2.1.val % 12)).read .real
  have reads (lane : Fin 12) : src (row,lane,PUnit.unit) = store32 (PanelSoftmaxWords.wideFirstRow lane) := by
    change (s.mem "candidate_vmasked_fill"
      (offset / 144 % 8 * 144 + offset / 12 % 12 * 12 + lane.val % 12)).read .real = _
    erw [group, query, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt lane.isLt, input g lane, read_fp]
  change (At426.evaluate (AngleWords.base rest) rows reuse s).val.mem "candidate_vsoftmax" offset = _
  simp only [At426.evaluate]
  erw [dense_at rows "candidate_vsoftmax" _ _ offset inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change Cell.mk .real (PanelSoftmaxWords.softmaxValue (elementary (AngleWords.base rest)) src row
    ((s.mem "candidate_vmasked_fill" (offset / 144 % 8 * 144 +
      offset / 12 % 12 * 12 + offset % 12)).read .real)) = _
  erw [group, query, key, Nat.zero_mul, Nat.add_zero, input g j, read_fp,
    PanelSoftmaxWords.new_probability (local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile
      (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.withSincos
        (local_mla_fa4_absorb_fwd.NormalizationWords.withKeyWidth rest))) src row j reads]
  rfl


theorem narrow (rest : Algebra Word) (reuse : Bool) (rows : Nat) (s : State Word) (complete : 1152≤rows)
    (input : FirstRow s "candidate_vsoftmax" 8 (fun j=>fp (PanelSoftmaxWords.firstProbability j))) :
    FirstRow (At437.evaluate (AngleWords.base rest) rows reuse s).val "candidate_vto_copy_33" 8 (fun j=>bf (weight16 j)) := by
  intro g j
  let i := g.val*144+j.val
  have gb := g.isLt
  have jb := j.isLt
  have inside : i<rows := by unfold i; omega
  have group : i/144%8=g.val := by unfold i; omega
  have row : i/12%12=0 := by unfold i; omega
  have key : i%12=j.val := by unfold i; omega
  change (At437.evaluate (AngleWords.base rest) rows reuse s).val.mem "candidate_vto_copy_33" i=_
  simp only [At437.evaluate]
  erw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_33" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change Cell.mk .bf16 ((model (AngleWords.base rest)).cast none .real .bf16
    ((s.mem "candidate_vsoftmax" (i/144%8*144+i/12%12*12+i%12)).read .real))=_
  erw [group,row,key,Nat.zero_mul,Nat.add_zero,input g j,read_fp]
  have value : FP.cast .bf16 .ieeeValue (PanelSoftmaxWords.firstProbability j) = weight16 j := by
    by_cases origin : j.val = 0
    · simp only [PanelSoftmaxWords.firstProbability, weight16, if_pos origin]
      decide +kernel
    · simp only [PanelSoftmaxWords.firstProbability, weight16, if_neg origin]
      decide +kernel
  exact congrArg bf value


#axiomsClean add
#axiomsClean scale
#axiomsClean mask
#axiomsClean softmax
#axiomsClean narrow

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.PanelFirstRow
