import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreAddition
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage57
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage61
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreStage62

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateFirstRowWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity softmaxValue)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 17000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def First (s : State Word) (region : RegionName) (word : Cell Word) : Prop :=
  ∀ g : Fin 8, s.mem region (g.val * 16384) = word

private theorem group_index (g : Fin 8) :
    g.val * 16384 / 16384 % 8 * 16384 + g.val * 16384 / 128 % 128 * 128 +
      g.val * 16384 % 128 = g.val * 16384 := by
  have fits := g.isLt
  omega

theorem add (M : Algebra Word) (s : State Word) (rows : Nat) (complete : 131072 ≤ rows)
    (rotary : First s "candidate_vbmm_1" (fp zero32))
    (latent : MemoryAs s "candidate_vmm_3" 131072 (fun _ => fp scoreWord)) :
    First (ScoreAddition.evaluate M rows s).val "candidate_vadd_6" (fp scoreWord) := by
  intro g
  have live := g.isLt
  let i := g.val * 16384
  have inside : i < rows := by
    dsimp [i]
    omega
  change (ScoreAddition.evaluate M rows s).val.mem "candidate_vadd_6" i = _
  simp only [ScoreAddition.evaluate]
  rw [dense_at rows "candidate_vadd_6" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, i]
  rw [group_index, rotary g, read_fp, latent _ (by omega), read_fp]
  change fp (FP.add .ieeeValue zero32 scoreWord) = fp scoreWord
  exact congrArg fp (by decide +kernel)

theorem scale (M : Algebra Word) (s : State Word) (rows : Nat) (complete : 131072 ≤ rows)
    (input : First s "candidate_vadd_6" (fp scoreWord)) :
    First (ScoreStage57.evaluate M rows s).val "candidate_vmul_19" (fp scaledScore) := by
  intro g
  have live := g.isLt
  let i := g.val * 16384
  have inside : i < rows := by
    dsimp [i]
    omega
  change (ScoreStage57.evaluate M rows s).val.mem "candidate_vmul_19" i = _
  simp only [ScoreStage57.evaluate]
  rw [dense_at rows "candidate_vmul_19" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, i]
  rw [group_index, input g, read_fp, (mapped_literals M _).2.2.2.2.2.2.2.1]
  rfl

theorem mask (M : Algebra Word) (s : State Word) (rows : Nat) (complete : 131072 ≤ rows)
    (off : MemoryAs s "candidate_vgt" 16384 (fun i => predicate (causalOff i)))
    (scores : First s "candidate_vmul_19" (fp scaledScore)) :
    FirstHeadRows (ScoreStage61.evaluate M rows s).val "candidate_vmasked_fill_2" 8
      (fun j => fp (wideFirstRow j)) := by
  intro g j
  let offset := g.val * 16384 + j.val
  have gs := g.isLt
  have js := j.isLt
  have inside : offset < rows := by
    dsimp [offset]
    omega
  have gh : offset / 16384 % 8 = g.val := by
    dsimp [offset]
    omega
  have qh : offset / 128 % 128 = 0 := by
    dsimp [offset]
    omega
  have kh : offset % 128 = j.val := by
    dsimp [offset]
    omega
  have maskStatus : causalOff j.val = decide (j.val ≠ 0) := by
    unfold causalOff
    rw [Nat.div_eq_of_lt js, Nat.zero_mod, Nat.mod_eq_of_lt js]
    by_cases h : j.val = 0
    · simp [h]
    · have positive : (0 : Int) < (j.val : Int) := by omega
      have lanePositive : (0 : Fin 128) < j := Nat.pos_of_ne_zero h
      simp [h, positive, lanePositive]
  change (ScoreStage61.evaluate M rows s).val.mem "candidate_vmasked_fill_2" offset = _
  simp only [ScoreStage61.evaluate]
  rw [dense_at rows "candidate_vmasked_fill_2" _ _ offset inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, gh, qh, kh, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [off j.val (by omega), read_predicate, maskStatus]
  by_cases first : j.val = 0
  · simp only [first, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [scores g, read_fp]
    simp [wideFirstRow, first, AngleWords.cast_same]
    rfl
  · have negative : (model M).negInf = store32 negativeInfinity := rfl
    simp [wideFirstRow, first, AngleWords.cast_same, negative]
    rfl

theorem softmax (rest : Algebra Word) (s : State Word) (rows : Nat) (complete : 131072 ≤ rows)
    (input : FirstHeadRows s "candidate_vmasked_fill_2" 8 (fun j => fp (wideFirstRow j))) :
    FirstHeadRows (ScoreStage62.evaluate (witnessRest rest) rows s).val "candidate_vsoftmax" 8
      (fun j => fp (firstProbability j)) := by
  intro g j
  let offset := g.val * 16384 + j.val
  have gs := g.isLt
  have js := j.isLt
  have inside : offset < rows := by
    dsimp [offset]
    omega
  have group : offset / 16384 % 8 = g.val := by
    dsimp [offset]
    omega
  have query : offset / 128 % 128 = 0 := by
    dsimp [offset]
    omega
  have key : offset % 128 = j.val := by
    dsimp [offset]
    omega
  let row : Fin rows := ⟨offset, inside⟩
  let src : Values Word .real [rows,128] := fun t => (s.mem "candidate_vmasked_fill_2"
    (t.1.val / 16384 % 8 * 16384 + t.1.val / 128 % 128 * 128 + t.2.1.val % 128)).read .real
  have reads (lane : Fin 128) : src (row,lane,PUnit.unit) = store32 (wideFirstRow lane) := by
    change (s.mem "candidate_vmasked_fill_2"
      (offset / 16384 % 8 * 16384 + offset / 128 % 128 * 128 + lane.val % 128)).read .real = _
    rw [group, query, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt lane.isLt, input g lane, read_fp]
  change (ScoreStage62.evaluate (witnessRest rest) rows s).val.mem "candidate_vsoftmax" offset = _
  simp only [ScoreStage62.evaluate]
  rw [dense_at rows "candidate_vsoftmax" _ _ offset inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change Cell.mk .real (softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "candidate_vmasked_fill_2" (offset / 16384 % 8 * 16384 +
      offset / 128 % 128 * 128 + offset % 128)).read .real)) = _
  rw [group, query, key, Nat.zero_mul, Nat.add_zero, input g j, read_fp,
    new_probability rest src row j reads]
  rfl

#axiomsClean add
#axiomsClean scale
#axiomsClean mask
#axiomsClean softmax

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateFirstRowWords
