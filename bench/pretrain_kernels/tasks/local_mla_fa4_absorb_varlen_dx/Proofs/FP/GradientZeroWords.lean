import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.WideScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientZeroWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed foldl_words)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic model bf nan_propagation dot_zero_literal headLane32 scoreScale)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero fp32_product fp32_accumulate)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (zero_mul_head head_mul_zero weight_mul_zero)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem zero_magnitude : IsZero zero32 := ⟨Bool.false, rfl⟩

theorem sub : FP.sub .ieeeValue zero32 zero32 = zero32 := by decide +kernel

theorem mul : FP.mul .ieeeValue zero32 zero32 = zero32 := by decide +kernel

theorem scaled : FP.mul .ieeeValue zero32 scoreScale = zero32 := by decide +kernel

theorem narrowed : FP.cast .bf16 .ieeeValue zero32 = plus16 := by decide +kernel

theorem left_head (q : Bool) (w : FP.Value .fp32)
    (known : w = WideScoreWords.headWord q ∨ IsZero w) : IsZero (FP.mul .ieeeValue w zero32) := by
  rcases known with rfl | zero
  · exact ⟨Bool.false, head_mul_zero q Bool.true⟩
  · exact fp32_product zero zero_magnitude

theorem right_head (q : Bool) (w : FP.Value .fp32)
    (known : w = WideScoreWords.headWord q ∨ IsZero w) : IsZero (FP.mul .ieeeValue zero32 w) := by
  rcases known with rfl | zero
  · exact ⟨Bool.false, zero_mul_head q Bool.true⟩
  · exact fp32_product zero_magnitude zero

theorem probability_times_zero (active : Bool) :
    FP.mul .ieeeValue (if active then one32 else zero32) zero32 = zero32 :=
  weight_mul_zero active

theorem zero_sum {n : Nat} (f : Fin n → FP.Value .fp32) (zeros : ∀ i, IsZero (f i)) :
    (List.finRange n).foldl (fun acc i => FP.add .ieeeValue acc (f i)) zero32 = zero32 := by
  exact foldl_fixed _ _ _ (fun j _ => fp32_accumulate (zeros j))

theorem dot {m k n : Nat} (rest : Algebra Word) (a : Values Word .real [m, k])
    (b : Values Word .real [k, n]) (i : TileIndex [m, n])
    (terms : ∀ j : Fin k, IsZero (FP.mul .ieeeValue
      (a (i.1, j, PUnit.unit)).f32 (b (j, i.2.1, PUnit.unit)).f32)) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] a b i = store32 zero32 := by
  rcases i with ⟨row, col, ⟨⟩⟩
  simp only [values, dot_zero_literal]
  let p (j : Fin k) :=
    FP.mul .ieeeValue (a (row, j, PUnit.unit)).f32 (b (j, col, PUnit.unit)).f32
  exact (foldl_words (List.finRange k) p zero32).trans (congrArg store32 (zero_sum p terms))

theorem bf16_dot {m k n : Nat} (rest : Algebra Word) (a : Values Word .bf16 [m, k])
    (b : Values Word .bf16 [k, n]) (i : TileIndex [m, n])
    (terms : ∀ j : Fin k, IsZero (FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (a (i.1, j, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (b (j, i.2.1, PUnit.unit)).bf))) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] a b i)) = bf plus16 := by
  have dot : values (scalar (arithmetic rest)) .bf16 .bf16 [] a b i = store32 zero32 := by
    rcases i with ⟨row, col, ⟨⟩⟩
    simp only [values, dot_zero_literal]
    let p (j : Fin k) := FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (a (row, j, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (b (j, col, PUnit.unit)).bf)
    exact (foldl_words (List.finRange k) p zero32).trans (congrArg store32 (zero_sum p terms))
  rw [dot]
  exact congrArg bf nan_propagation.2.2.2.2.2

#axiomsClean sub
#axiomsClean mul
#axiomsClean scaled
#axiomsClean narrowed
#axiomsClean left_head
#axiomsClean right_head
#axiomsClean probability_times_zero
#axiomsClean zero_sum
#axiomsClean dot
#axiomsClean bf16_dot

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientZeroWords
