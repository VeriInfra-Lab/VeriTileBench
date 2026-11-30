import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.RotaryDotWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed foldl_trigger foldl_words positiveInf16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (arithmetic bf dot_zero_literal model headLane head_values scoreWord)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
open ZeroWords (IsZero fp32_product fp32_accumulate)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem accumulate_zeros {n : Nat} (p : Fin n → FP.Value .fp32)
    (products : ∀ lane, IsZero (p lane)) :
    (List.finRange n).foldl (fun acc lane => FP.add .ieeeValue acc (p lane)) zero32 = zero32 := by
  apply foldl_fixed
  intro lane _
  exact fp32_accumulate (products lane)

/-- The accumulation rounds to +0 even when individual rotary lanes contain -0. -/
theorem candidate_score {m k n : Nat} (rest : Algebra Word)
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n])
    (i : TileIndex [m,n])
    (leftZeros : ∀ lane : Fin k, IsZero (left (i.1,lane,PUnit.unit)).f32)
    (rightZeros : ∀ lane : Fin k, IsZero (right (lane,i.2.1,PUnit.unit)).f32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 zero32 := by
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [values, dot_zero_literal]
  let p (lane : Fin k) :=
    FP.mul .ieeeValue (left (row,lane,PUnit.unit)).f32 (right (lane,col,PUnit.unit)).f32
  exact (foldl_words (List.finRange k) p zero32).trans
    (congrArg store32 (accumulate_zeros p (fun lane => fp32_product (leftZeros lane) (rightZeros lane))))

private theorem score_add_zero {x : FP.Value .fp32} (zero : IsZero x) :
    FP.add .ieeeValue scoreWord x = scoreWord := by
  obtain ⟨sign, rfl⟩ := zero
  cases sign <;> decide +kernel

private theorem accumulate_reference {k : Nat} (positive : 0 < k) (p : Fin k → FP.Value .fp32)
    (head : p ⟨0,positive⟩ = scoreWord)
    (zeros : ∀ lane : Fin k, lane.val ≠ 0 → IsZero (p lane)) :
    (List.finRange k).foldl (fun acc lane => FP.add .ieeeValue acc (p lane)) zero32 = scoreWord := by
  let origin : Fin k := ⟨0,positive⟩
  apply foldl_trigger _ _ origin _ _ (fun acc => acc = zero32)
  · rfl
  · simp
  · exact List.nodup_finRange k
  · intro acc zero lane _ beyond
    subst acc
    exact fp32_accumulate (zeros lane (fun first => beyond (Fin.ext first)))
  · intro acc zero
    subst acc
    change FP.add .ieeeValue zero32 (p ⟨0,positive⟩) = scoreWord
    rw [head]
    exact head_values.2.2.2.1
  · intro lane _ beyond
    exact score_add_zero (zeros lane (fun first => beyond (Fin.ext first)))

/-- One nonzero lane determines the reference score. Either sign of zero in the
remaining lanes preserves the score and its overflow when stored to BF16. -/
theorem reference_score {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (i : TileIndex [m,n])
    (leftFirst : left (i.1,⟨0,positive⟩,PUnit.unit) = store16 (headLane Bool.true Bool.true))
    (rightFirst : right (⟨0,positive⟩,i.2.1,PUnit.unit) = store16 (headLane Bool.false Bool.true))
    (leftZeros : ∀ lane : Fin k, lane.val ≠ 0 → IsZero (left (i.1,lane,PUnit.unit)).bf)
    (rightZeros : ∀ lane : Fin k, lane.val ≠ 0 → IsZero (right (lane,i.2.1,PUnit.unit)).bf) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf positiveInf16 := by
  rcases i with ⟨row,col,⟨⟩⟩
  let p (lane : Fin k) := FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue (left (row,lane,PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (right (lane,col,PUnit.unit)).bf)
  have head : p ⟨0,positive⟩ = scoreWord := by
    simp only [p, leftFirst, rightFirst]
    exact head_values.2.2.1
  have zeros (lane : Fin k) (later : lane.val ≠ 0) : IsZero (p lane) :=
    fp32_product (ZeroWords.widen (leftZeros lane later)) (ZeroWords.widen (rightZeros lane later))
  have sum : values (scalar (arithmetic rest)) .bf16 .bf16 [] left right (row,col,PUnit.unit) =
      store32 scoreWord := by
    simp only [values, dot_zero_literal]
    exact (foldl_words (List.finRange k) p zero32).trans
      (congrArg store32 (accumulate_reference positive p head zeros))
  rw [sum]
  exact congrArg bf head_values.2.2.2.2.2

#axiomsClean accumulate_zeros
#axiomsClean candidate_score
#axiomsClean score_add_zero
#axiomsClean accumulate_reference
#axiomsClean reference_score

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.RotaryDotWords
