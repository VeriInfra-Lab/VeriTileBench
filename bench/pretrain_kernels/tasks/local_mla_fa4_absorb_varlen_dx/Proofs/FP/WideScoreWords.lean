import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.RotaryDotWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.WideScoreWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_trigger foldl_words)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic dot_zero_literal headLane head_values scoreWord)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero fp32_product fp32_accumulate)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
attribute [local irreducible] List.finRange TileShape.allIndices

def headWord (query : Bool) : FP.Value .fp32 :=
  FP.cast .fp32 .ieeeValue (headLane query Bool.true)

private theorem add_zero {w : FP.Value .fp32} (zero : IsZero w) :
    FP.add .ieeeValue scoreWord w = scoreWord := by
  obtain ⟨sign, rfl⟩ := zero
  cases sign <;> decide +kernel

private theorem accumulate {n : Nat} (positive : 0 < n) (p : Fin n → FP.Value .fp32)
    (first : p ⟨0, positive⟩ = scoreWord)
    (rest : ∀ i, i.val ≠ 0 → IsZero (p i)) :
    (List.finRange n).foldl (fun sum i => FP.add .ieeeValue sum (p i)) zero32 = scoreWord := by
  let origin : Fin n := ⟨0, positive⟩
  apply foldl_trigger _ _ origin _ _ (fun sum => sum = zero32)
  · rfl
  · simp
  · exact List.nodup_finRange n
  · intro sum atZero i _ later
    subst sum
    exact fp32_accumulate (rest i (fun same => later (Fin.ext same)))
  · intro sum atZero
    subst sum
    change FP.add .ieeeValue zero32 (p ⟨0, positive⟩) = scoreWord
    rw [first]
    exact head_values.2.2.2.1
  · intro i _ later
    exact add_zero (rest i (fun same => later (Fin.ext same)))

theorem score {rows inner cols : Nat} (rest : Algebra Word) (positive : 0 < inner)
    (q : Values Word .real [rows, inner]) (k : Values Word .real [inner, cols])
    (i : TileIndex [rows, cols])
    (query : (q (i.1, ⟨0, positive⟩, PUnit.unit)).f32 = headWord Bool.true)
    (key : (k (⟨0, positive⟩, i.2.1, PUnit.unit)).f32 = headWord Bool.false)
    (qZero : ∀ j : Fin inner, j.val ≠ 0 → IsZero (q (i.1, j, PUnit.unit)).f32)
    (kZero : ∀ j : Fin inner, j.val ≠ 0 → IsZero (k (j, i.2.1, PUnit.unit)).f32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] q k i = store32 scoreWord := by
  rcases i with ⟨row, col, ⟨⟩⟩
  simp only [values, dot_zero_literal]
  let product (j : Fin inner) :=
    FP.mul .ieeeValue (q (row, j, PUnit.unit)).f32 (k (j, col, PUnit.unit)).f32
  have first : product ⟨0, positive⟩ = scoreWord := by
    simp only [product, query, key]
    exact head_values.2.2.1
  have zeros (j : Fin inner) (later : j.val ≠ 0) : IsZero (product j) :=
    fp32_product (qZero j later) (kZero j later)
  exact (foldl_words (List.finRange inner) product zero32).trans
    (congrArg store32 (accumulate positive product first zeros))

#axiomsClean add_zero
#axiomsClean accumulate
#axiomsClean score

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.WideScoreWords
