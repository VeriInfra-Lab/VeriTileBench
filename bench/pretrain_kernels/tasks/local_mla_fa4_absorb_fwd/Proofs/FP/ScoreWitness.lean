import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Words

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness

open VeriTile Triton
open VeriTile.Triton.FP.NonAbsorbWideScore
  (gammaScale projectionScale keyWord queryWord scoreWord scoreScale)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def keyGammaParameter : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3da00000
def keyWeightParameter : FP.Value .fp32 := FP.Value.ofBits .fp32 0x61b230e0
def keyLatent : FP.Value .bf16 := FP.Value.ofBits .bf16 0x3f81
def keyWeight : FP.Value .bf16 := FP.Value.ofBits .bf16 0x5f7c
def absorbed : FP.Value .bf16 := FP.Value.ofBits .bf16 0x7f7e

abbrev scaledGamma := FP.mul .ieeeValue keyGammaParameter gammaScale
abbrev addedGamma := FP.add .ieeeValue scaledGamma (FP.Value.ofBits .fp32 0x3f800000)

private def multiply (a b : FP.Value .bf16) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue a) (FP.cast .fp32 .ieeeValue b)

theorem gamma_rounds :
    FP.cast .bf16 .ieeeValue addedGamma = keyLatent := by
  decide +kernel

theorem projection_weight_rounds :
    FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue keyWeightParameter projectionScale) = keyWeight := by
  decide +kernel

theorem projected_key_rounds :
    FP.cast .bf16 .ieeeValue (multiply keyLatent keyWeight) = keyWord := by
  decide +kernel

theorem original_score_rounds :
    multiply queryWord keyWord = scoreWord ∧
    FP.cast .bf16 .ieeeValue scoreWord = positiveInf16 := by
  decide +kernel

theorem absorbed_query_rounds :
    FP.cast .bf16 .ieeeValue (multiply queryWord keyWeight) = absorbed := by
  decide +kernel

theorem candidate_score_rounds :
    multiply absorbed keyLatent = scoreWord ∧
    FP.mul .ieeeValue (FP.add .ieeeValue zero32 scoreWord) scoreScale = VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore := by
  decide +kernel

#axiomsClean gamma_rounds
#axiomsClean projection_weight_rounds
#axiomsClean projected_key_rounds
#axiomsClean original_score_rounds
#axiomsClean absorbed_query_rounds
#axiomsClean candidate_score_rounds

end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ScoreWitness
