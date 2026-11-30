import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessValueWords

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)


noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

private abbrev normalizedGamma := FP.cast .fp32 .ieeeValue queryWord

private theorem first_product :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 0)) (FP.cast .fp32 .ieeeValue queryWord) =
      normalizedGamma ∧ FP.add .ieeeValue zero32 normalizedGamma = normalizedGamma ∧
      FP.add .ieeeValue normalizedGamma zero32 = normalizedGamma ∧
      FP.cast .bf16 .ieeeValue normalizedGamma = queryWord := by
  decide +kernel

private theorem tail_product (j : Fin 128) (off : j.val ≠ 0) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (weight16 j))
      (FP.cast .fp32 .ieeeValue queryWord) = zero32 := by
  unfold weight16 firstProbability
  rw [if_neg off]
  decide +kernel

/-- The first query has one unit probability and 127 positive zero probabilities. -/
theorem first_value {m n : Nat} (rest : Algebra Word)
    (probability : Values Word .bf16 [m,128]) (latent : Values Word .bf16 [128,n])
    (i : TileIndex [m,n])
    (readsProb : ∀ j : Fin 128, probability (i.1,j,PUnit.unit) = store16 (weight16 j))
    (readsLatent : ∀ j : Fin 128, latent (j,i.2.1,PUnit.unit) = store16 queryWord) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i)) = bf queryWord := by
  have value : values (scalar (arithmetic rest)) .bf16 .bf16 [] probability latent i = store32 normalizedGamma := by
    apply sparse_dot_bf16 rest (by decide : 0 < 128) probability latent i normalizedGamma _ _
      first_product.2.1 first_product.2.2.1
    · rw [readsProb, readsLatent]
      exact first_product.1
    · intro j hj
      rw [readsProb j, readsLatent j]
      exact tail_product j hj
  rw [value]
  exact congrArg bf first_product.2.2.2

theorem latent_times_zero :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue queryWord)
      (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
  decide +kernel

#axiomsClean first_value
#axiomsClean latent_times_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.WitnessValueWords
