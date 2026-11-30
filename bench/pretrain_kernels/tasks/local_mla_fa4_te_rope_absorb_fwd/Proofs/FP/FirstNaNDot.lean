import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.OverflowRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FirstNaNDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (nan32 foldl_fixed foldl_words)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (bf model arithmetic nan16 nan_zero_product dot_zero_literal)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (scalar values)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem accumulation {n : Nat} (p : Fin (n + 1) → FP.Value .fp32)
    (first : p 0 = nan32) :
    (List.finRange (n + 1)).foldl (fun acc i => FP.add .ieeeValue acc (p i)) zero32 = nan32 := by
  rw [List.finRange_succ, List.foldl_cons, first]
  have initial : FP.add .ieeeValue zero32 nan32 = nan32 := by decide +kernel
  rw [initial]
  exact foldl_fixed _ _ _ (fun i _ => OverflowRow.add_left_nan (p i))

/-- One NaN product in the first reduction lane fixes the BF16 output word. -/
theorem word {m k n : Nat} (rest : Algebra Word)
    (lhs : Values Word .bf16 [m,k+1]) (rhs : Values Word .bf16 [k+1,n]) (i : TileIndex [m,n])
    (first : lhs (i.1,0,PUnit.unit) = store16 nan16)
    (weight : rhs (0,i.2.1,PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i)) = bf nan16 := by
  rcases i with ⟨row, col, ⟨⟩⟩
  let product (j : Fin (k + 1)) :=
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (row,j,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (j,col,PUnit.unit)).bf)
  have initial : product 0 = nan32 := by
    unfold product
    rw [first, weight]
    exact nan_zero_product
  have value : values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs (row,col,PUnit.unit) =
      store32 nan32 := by
    simp only [values, dot_zero_literal]
    have done := foldl_words (List.finRange (k + 1)) product zero32
    change (List.finRange (k + 1)).foldl
      (fun acc j => store32 (FP.add .ieeeValue acc.f32 (product j))) (store32 zero32) = _
    exact done.trans (congrArg store32 (accumulation product initial))
  rw [value]
  rfl

#axiomsClean word

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FirstNaNDot
