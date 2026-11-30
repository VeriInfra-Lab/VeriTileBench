import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.WideDotWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (scoreWord queryWord keyWord arithmetic headLane head_values dot_zero_literal)
open VeriTile.Triton.FP.FA4MLA (foldl_trigger foldl_words)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero fp32_product fp32_accumulate)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

private theorem add_zero {v : FP.Value .fp32} (zero : IsZero v) :
    FP.add .ieeeValue scoreWord v = scoreWord := by
  obtain ⟨sign, rfl⟩ := zero
  cases sign <;> decide +kernel

private theorem fold {k : Nat} (positive : 0 < k) (product : Fin k → FP.Value .fp32)
    (first : product ⟨0, positive⟩ = scoreWord)
    (later : ∀ j, j.val ≠ 0 → IsZero (product j)) :
    (List.finRange k).foldl (fun acc j => FP.add .ieeeValue acc (product j)) zero32 = scoreWord := by
  let origin : Fin k := ⟨0, positive⟩
  apply foldl_trigger _ _ origin _ _ (fun acc => acc = zero32)
  · rfl
  · simp
  · exact List.nodup_finRange k
  · intro acc empty j _ off
    subst acc
    exact fp32_accumulate (later j (fun h => off (Fin.ext h)))
  · intro acc empty
    subst acc
    change FP.add .ieeeValue zero32 (product ⟨0, positive⟩) = scoreWord
    rw [first]
    exact head_values.2.2.2.1
  · intro j _ off
    exact add_zero (later j (fun h => off (Fin.ext h)))

/-- With the same BF16 head words as the reference, widening before the dot
keeps the first score finite in FP32. -/
theorem observed {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .real [m, k]) (right : Values Word .real [k, n])
    (i : TileIndex [m, n])
    (leftFirst : left (i.1, ⟨0, positive⟩, PUnit.unit) =
      store32 (FP.cast .fp32 .ieeeValue (headLane Bool.true Bool.true)))
    (rightFirst : right (⟨0, positive⟩, i.2.1, PUnit.unit) =
      store32 (FP.cast .fp32 .ieeeValue (headLane Bool.false Bool.true)))
    (leftLater : ∀ j : Fin k, j.val ≠ 0 → IsZero (left (i.1, j, PUnit.unit)).f32)
    (rightLater : ∀ j : Fin k, j.val ≠ 0 → IsZero (right (j, i.2.1, PUnit.unit)).f32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 scoreWord := by
  rcases i with ⟨row, col, ⟨⟩⟩
  let product (j : Fin k) :=
    FP.mul .ieeeValue (left (row, j, PUnit.unit)).f32 (right (j, col, PUnit.unit)).f32
  have first : product ⟨0, positive⟩ = scoreWord := by
    have words :
        FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue queryWord)
          (FP.cast .fp32 .ieeeValue keyWord) = scoreWord :=
      head_values.2.2.1
    simp only [product, leftFirst, rightFirst, store32, headLane, Bool.false_eq_true,
      ↓reduceIte]
    exact words
  have later (j : Fin k) (outside : j.val ≠ 0) : IsZero (product j) :=
    fp32_product (leftLater j outside) (rightLater j outside)
  simp only [values, dot_zero_literal]
  exact (foldl_words (List.finRange k) product zero32).trans (congrArg store32 (fold positive product first later))

#axiomsClean add_zero
#axiomsClean fold
#axiomsClean observed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.WideDotWords
