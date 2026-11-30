import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.GradientWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4MLA.Decode (constant_nan_denominator)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic bf model nan16 uniform_dot zero_product zero_result)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (scalar values)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem zero_times_nan :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue plus16) (FP.cast .fp32 .ieeeValue nan16) = nan32 := by
  decide +kernel

theorem reference_gradient {m k n : Nat} (rest : Algebra Word)
    (left : Values Word .bf16 [m,k+1]) (right : Values Word .bf16 [k+1,n])
    (i : TileIndex [m,n])
    (upstream : ∀ l : Fin (k+1), left (i.1,l,PUnit.unit) = store16 plus16)
    (attention : ∀ l : Fin (k+1), right (l,i.2.1,PUnit.unit) = store16 nan16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf nan16 := by
  apply uniform_dot rest left right i nan32 nan32 _ (constant_nan_denominator k)
  intro l
  rw [upstream,attention]
  exact zero_times_nan

theorem candidate_gradient {m k n : Nat} (rest : Algebra Word)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (i : TileIndex [m,n])
    (upstream : ∀ l : Fin k, left (i.1,l,PUnit.unit) = store16 plus16)
    (attention : ∀ l : Fin k, right (l,i.2.1,PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf plus16 := by
  apply zero_result rest left right i
  intro l
  rw [upstream, attention]
  exact zero_product

#axiomsClean reference_gradient
#axiomsClean candidate_gradient

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.GradientWords
