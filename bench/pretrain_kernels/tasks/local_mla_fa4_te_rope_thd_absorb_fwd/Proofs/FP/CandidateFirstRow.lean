import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FirstAttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScoreAdd
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScoreScale
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScorePredicate
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScoreMask
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScoreSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScoreCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstRow

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (cast_same)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def FirstRow (s : State Word) (r : RegionName) (groups : Nat) (words : Fin 48 → Cell Word) : Prop :=
  ∀ (g : Fin groups) (i : Fin 48), s.mem r (g.val * 2304 + i.val) = words i

def weight16 (i : Fin 48) : FP.Value .bf16 :=
  if i.val = 0 then one16 else plus16

def First (s : State Word) (region : RegionName) (word : Cell Word) : Prop :=
  ∀ g : Fin 8, s.mem region (g.val * 2304) = word

private theorem group_index (g : Fin 8) :
    g.val * 2304 / 2304 % 8 * 2304 + g.val * 2304 / 48 % 48 * 48 +
      g.val * 2304 % 48 = g.val * 2304 := by
  have fits := g.isLt
  omega

theorem add (M : Algebra Word) (s : State Word) (rows : Nat) (complete : 18432 ≤ rows)
    (rotary : First s "candidate_vbmm_3" (fp zero32))
    (latent : MemoryAs s "candidate_vmm_3" 18432 (fun _ => fp scoreWord)) :
    First (CandidateScoreAdd.evaluate M rows s).val "candidate_vadd_7" (fp scoreWord) := by
  intro g
  have live := g.isLt
  let i := g.val * 2304
  have inside : i < rows := by
    dsimp [i]
    omega
  change (CandidateScoreAdd.evaluate M rows s).val.mem "candidate_vadd_7" i = _
  simp only [CandidateScoreAdd.evaluate]
  rw [dense_at rows "candidate_vadd_7" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, i]
  rw [group_index, rotary g, read_fp, latent _ (by omega), read_fp]
  change fp (FP.add .ieeeValue zero32 scoreWord) = fp scoreWord
  exact congrArg fp (by decide +kernel)

theorem scale (M : Algebra Word) (s : State Word) (rows : Nat) (complete : 18432 ≤ rows)
    (input : First s "candidate_vadd_7" (fp scoreWord)) :
    First (CandidateScoreScale.evaluate M rows s).val "candidate_vmul_23" (fp FP.NonAbsorbWideScore.scaledScore) := by
  intro g
  have live := g.isLt
  let i := g.val * 2304
  have inside : i < rows := by
    dsimp [i]
    omega
  change (CandidateScoreScale.evaluate M rows s).val.mem "candidate_vmul_23" i = _
  simp only [CandidateScoreScale.evaluate]
  rw [dense_at rows "candidate_vmul_23" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, i]
  rw [group_index, input g, read_fp, (mapped_literals M _).2.2.2.2.2.2.2.1]
  rfl

theorem mask (M : Algebra Word) (s : State Word) (rows : Nat) (complete : 18432 ≤ rows)
    (off : MemoryAs s "candidate_vgt" 2304 (fun i => predicate (CandidateScorePredicate.causalMask i)))
    (scores : First s "candidate_vmul_23" (fp FP.NonAbsorbWideScore.scaledScore)) :
    FirstRow (CandidateScoreMask.evaluate M rows s).val "candidate_vmasked_fill" 8
      (fun j => fp (FirstAttentionWords.wideFirstRow j)) := by
  intro g j
  let offset := g.val * 2304 + j.val
  have gs := g.isLt
  have js := j.isLt
  have inside : offset < rows := by
    dsimp [offset]
    omega
  have gh : offset / 2304 % 8 = g.val := by
    dsimp [offset]
    omega
  have qh : offset / 48 % 48 = 0 := by
    dsimp [offset]
    omega
  have kh : offset % 48 = j.val := by
    dsimp [offset]
    omega
  have maskStatus : CandidateScorePredicate.causalMask j.val = decide (j.val ≠ 0) := by
    unfold CandidateScorePredicate.causalMask
    rw [Nat.div_eq_of_lt js, Nat.zero_mod, Nat.mod_eq_of_lt js]
    by_cases h : j.val = 0
    · simp [h]
    · have positive : (0 : Int) < (j.val : Int) := by omega
      have lanePositive : (0 : Fin 48) < j := Nat.pos_of_ne_zero h
      simp [h, positive, lanePositive]
  change (CandidateScoreMask.evaluate M rows s).val.mem "candidate_vmasked_fill" offset = _
  simp only [CandidateScoreMask.evaluate]
  rw [dense_at rows "candidate_vmasked_fill" _ _ offset inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load, gh, qh, kh, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [off j.val (by omega), read_predicate, maskStatus]
  by_cases first : j.val = 0
  · simp only [first, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [scores g, read_fp]
    simp [FirstAttentionWords.wideFirstRow, first, cast_same]
    rfl
  · have negative : (model M).negInf = store32 negativeInfinity := rfl
    simp [FirstAttentionWords.wideFirstRow, first, cast_same, negative]
    rfl

theorem softmax (rest : Algebra Word) (s : State Word) (rows : Nat) (complete : 18432 ≤ rows)
    (input : FirstRow s "candidate_vmasked_fill" 8 (fun j => fp (FirstAttentionWords.wideFirstRow j))) :
    FirstRow (CandidateScoreSoftmax.evaluate (witnessRest rest) rows s).val "candidate_vsoftmax" 8
      (fun j => fp (FirstAttentionWords.firstProbability j)) := by
  intro g j
  let offset := g.val * 2304 + j.val
  have gs := g.isLt
  have js := j.isLt
  have inside : offset < rows := by
    dsimp [offset]
    omega
  have group : offset / 2304 % 8 = g.val := by
    dsimp [offset]
    omega
  have query : offset / 48 % 48 = 0 := by
    dsimp [offset]
    omega
  have key : offset % 48 = j.val := by
    dsimp [offset]
    omega
  let row : Fin rows := ⟨offset, inside⟩
  let src : Values Word .real [rows,48] := fun t => (s.mem "candidate_vmasked_fill"
    (t.1.val / 2304 % 8 * 2304 + t.1.val / 48 % 48 * 48 + t.2.1.val % 48)).read .real
  have reads (lane : Fin 48) : src (row,lane,PUnit.unit) = store32 (FirstAttentionWords.wideFirstRow lane) := by
    change (s.mem "candidate_vmasked_fill"
      (offset / 2304 % 8 * 2304 + offset / 48 % 48 * 48 + lane.val % 48)).read .real = _
    rw [group, query, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt lane.isLt, input g lane, read_fp]
  change (CandidateScoreSoftmax.evaluate (witnessRest rest) rows s).val.mem "candidate_vsoftmax" offset = _
  simp only [CandidateScoreSoftmax.evaluate]
  rw [dense_at rows "candidate_vsoftmax" _ _ offset inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change Cell.mk .real (FirstAttentionWords.softmaxValue (elementary (witnessRest rest)) src row
    ((s.mem "candidate_vmasked_fill" (offset / 2304 % 8 * 2304 +
      offset / 48 % 48 * 48 + offset % 48)).read .real)) = _
  rw [group, query, key, Nat.zero_mul, Nat.add_zero, input g j, read_fp,
    FirstAttentionWords.new_probability rest src row j reads]
  rfl


theorem narrow (rest : Algebra Word) (rows : Nat) (s : State Word) (complete : 18432≤rows)
    (input : FirstRow s "candidate_vsoftmax" 8 (fun j=>fp (FirstAttentionWords.firstProbability j))) :
    FirstRow (CandidateScoreCast.evaluate rest rows s).val "candidate_vto_copy_32" 8 (fun j=>bf (weight16 j)) := by
  intro g j
  let i := g.val*2304+j.val
  have gb := g.isLt
  have jb := j.isLt
  have inside : i<rows := by unfold i; omega
  have group : i/2304%8=g.val := by unfold i; omega
  have row : i/48%48=0 := by unfold i; omega
  have key : i%48=j.val := by unfold i; omega
  change (CandidateScoreCast.evaluate rest rows s).val.mem "candidate_vto_copy_32" i=_
  simp only [CandidateScoreCast.evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "candidate_vto_copy_32" _ _ i inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    canonical_fp32_load]
  change Cell.mk .bf16 ((model rest).cast none .real .bf16
    ((s.mem "candidate_vsoftmax" (i/2304%8*2304+i/48%48*48+i%48)).read .real))=_
  rw [group,row,key,Nat.zero_mul,Nat.add_zero,input g j,read_fp]
  have value : FP.cast .bf16 .ieeeValue (FirstAttentionWords.firstProbability j) = weight16 j := by
    by_cases origin : j.val = 0
    · simp only [FirstAttentionWords.firstProbability, weight16, if_pos origin]
      decide +kernel
    · simp only [FirstAttentionWords.firstProbability, weight16, if_neg origin]
      decide +kernel
  exact congrArg bf value


#axiomsClean add
#axiomsClean scale
#axiomsClean mask
#axiomsClean softmax
#axiomsClean narrow

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstRow
