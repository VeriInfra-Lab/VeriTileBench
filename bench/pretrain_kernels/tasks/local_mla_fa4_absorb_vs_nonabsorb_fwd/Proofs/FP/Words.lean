import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness.Words
open VeriTile Triton
open VeriTile.Triton.FP.NonAbsorbWideScore
  (gammaScale projectionScale one16 sixteen32 inverse16 queryWord keyWord scoreWord scoreScale)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

private def widen (w : FP.Value .bf16) : FP.Value .fp32 := FP.cast .fp32 .ieeeValue w

def headParameter : FP.Value .fp32 := sixteen32

def keyGammaParameter : FP.Value .fp32 := FP.Value.ofBits .fp32 0x61214000

def keyWeightParameter : FP.Value .fp32 := FP.Value.ofBits .fp32 0x61b39aea

theorem query_equals_one :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue headParameter inverse16) = one16 := by
  decide +kernel

theorem key_normalization_word :
    FP.cast .bf16 .ieeeValue
      (FP.add .ieeeValue (FP.mul .ieeeValue keyGammaParameter gammaScale) (widen one16)) = queryWord := by
  decide +kernel

theorem key_weight_word :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue keyWeightParameter projectionScale) = keyWord := by
  decide +kernel

/-- The reference narrows the projected key before the score dot. -/
theorem projected_key_overflows :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (widen queryWord) (widen keyWord)) =
      positiveInf16 := by
  decide +kernel

theorem reference_score_is_infinite :
    (FP.mul .ieeeValue (widen one16) (widen positiveInf16)).isInf = Bool.true := by
  decide +kernel

/-- The absorbed query keeps the weight exactly, so the candidate
multiplies the latent and weight in FP32 and scales a finite score. -/
theorem candidate_score_is_finite :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue (widen one16) (widen keyWord)) = keyWord ∧
    FP.mul .ieeeValue (widen keyWord) (widen queryWord) = scoreWord ∧
    FP.mul .ieeeValue (FP.add .ieeeValue zero32 scoreWord) scoreScale = FP.NonAbsorbWideScore.scaledScore ∧
    FP.NonAbsorbWideScore.scaledScore.isInf = Bool.false ∧
    FP.NonAbsorbWideScore.scaledScore.isNaN = Bool.false := by
  decide +kernel

#axiomsClean query_equals_one
#axiomsClean key_normalization_word
#axiomsClean key_weight_word
#axiomsClean projected_key_overflows
#axiomsClean reference_score_is_infinite
#axiomsClean candidate_score_is_finite

end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness.Words
