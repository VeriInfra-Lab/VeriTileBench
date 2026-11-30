import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.RowFold

namespace VeriTile.Triton.FP.FA4MLA
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section

def additiveLogit (j : Fin 128) : FP.Value .fp32 :=
  if j.val = 0 then zero32 else if j.val = 1 then positiveInfinity else mask32

def replacementLogit (j : Fin 128) : FP.Value .fp32 :=
  if j.val = 0 then zero32 else negativeInfinity

abbrev maximum32 (a b : FP.Value .fp32) := FP.MaximumExact.maximumValue a b

theorem additive_maximum :
    (List.finRange 128).foldl (fun a j => maximum32 a (additiveLogit j)) negativeInfinity =
      positiveInfinity := by
  apply foldl_trigger _ _ (1 : Fin 128) _ _
    (fun a => a = negativeInfinity ∨ a = zero32 ∨ a = mask32)
  · exact Or.inl rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ later
    have diff : j.val ≠ 1 := by
      intro same
      exact later (Fin.ext same)
    by_cases first : j.val = 0
    · rw [additiveLogit, if_pos first]
      rcases ha with eq | eq | eq <;> subst a <;> exact Or.inr (Or.inl (by decide +kernel))
    · rw [additiveLogit, if_neg first, if_neg diff]
      rcases ha with eq | eq | eq
      · subst a
        exact Or.inr (Or.inr (by decide +kernel))
      · subst a
        exact Or.inr (Or.inl (by decide +kernel))
      · subst a
        exact Or.inr (Or.inr (by decide +kernel))
  · intro a ha
    change maximum32 a positiveInfinity = positiveInfinity
    rcases ha with eq | eq | eq <;> subst a <;> decide +kernel
  · intro j _ _
    by_cases first : j.val = 0
    · rw [additiveLogit, if_pos first]
      decide +kernel
    · by_cases second : j.val = 1
      · rw [additiveLogit, if_neg first, if_pos second]
        decide +kernel
      · rw [additiveLogit, if_neg first, if_neg second]
        decide +kernel

theorem replacement_maximum :
    (List.finRange 128).foldl (fun a j => maximum32 a (replacementLogit j)) negativeInfinity =
      zero32 := by
  apply foldl_trigger _ _ (0 : Fin 128) _ _ (fun a => a = negativeInfinity)
  · rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ diff
    subst a
    have nonzero : j.val ≠ 0 := fun h => diff (Fin.ext h)
    rw [replacementLogit, if_neg nonzero]
    decide +kernel
  · intro a ha
    subst a
    decide +kernel
  · intro j _ _
    by_cases first : j.val = 0
    · rw [replacementLogit, if_pos first]
      decide +kernel
    · rw [replacementLogit, if_neg first]
      decide +kernel

def unnormalized (rest : Algebra Word) (p : Option ComputeDType)
    (logit highest : FP.Value .fp32) : Word :=
  (model rest).unary p .exp (store32 (FP.sub .ieeeValue logit highest))

theorem additive_exp (rest : Algebra Word) (p : Option ComputeDType) (j : Fin 128) :
    unnormalized rest p (additiveLogit j) positiveInfinity =
      store32 (if j.val = 1 then nan32 else zero32) := by
  by_cases special : j.val = 1
  · have outside : j.val ≠ 0 := by omega
    rw [if_pos special,additiveLogit,if_neg outside,if_pos special]
    rfl
  · rw [if_neg special]
    by_cases first : j.val = 0
    · rw [additiveLogit, if_pos first]
      rfl
    · rw [additiveLogit, if_neg first, if_neg special]
      unfold unnormalized
      rw [show FP.sub .ieeeValue mask32 positiveInfinity = negativeInfinity by decide +kernel]
      rfl

theorem replacement_exp (rest : Algebra Word) (p : Option ComputeDType) (j : Fin 128) :
    unnormalized rest p (replacementLogit j) zero32 =
      store32 (if j.val = 0 then one32 else zero32) := by
  by_cases first : j.val = 0
  · rw [if_pos first,replacementLogit,if_pos first]
    unfold unnormalized
    rw [show FP.sub .ieeeValue zero32 zero32 = zero32 by decide +kernel]
    rfl
  · rw [if_neg first,replacementLogit,if_neg first]
    rfl

theorem additive_denominator (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 128).foldl (fun a j =>
      FP.add .ieeeValue a (unnormalized rest p (additiveLogit j) positiveInfinity).f32) zero32
      = nan32 := by
  simp only [additive_exp,VeriTile.Triton.FP.PermutePair.store32]
  apply foldl_trigger _ _ (1 : Fin 128) _ _ (fun a => a = zero32)
  · rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ diff
    subst a
    rw [if_neg (show j.val ≠ (1 : Nat) from fun same => diff (Fin.ext same))]
    decide +kernel
  · intro a ha
    subst a
    decide +kernel
  · intro j _ _
    by_cases special : j.val = 1
    · rw [if_pos special]
      decide +kernel
    · rw [if_neg special]
      decide +kernel

theorem replacement_denominator (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 128).foldl (fun a j =>
      FP.add .ieeeValue a (unnormalized rest p (replacementLogit j) zero32).f32) zero32
      = one32 := by
  simp only [replacement_exp,VeriTile.Triton.FP.PermutePair.store32]
  apply foldl_trigger _ _ (0 : Fin 128) _ _ (fun a => a = zero32)
  · rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ diff
    subst a
    rw [if_neg (show j.val ≠ (0 : Nat) from fun same => diff (Fin.ext same))]
    decide +kernel
  · intro a ha
    subst a
    decide +kernel
  · intro j _ different
    rw [if_neg (show j.val ≠ (0 : Nat) from fun same => different (Fin.ext same))]
    decide +kernel

#axiomsClean additive_maximum
#axiomsClean replacement_maximum
#axiomsClean additive_exp
#axiomsClean replacement_exp
#axiomsClean additive_denominator
#axiomsClean replacement_denominator
end
end VeriTile.Triton.FP.FA4MLA
