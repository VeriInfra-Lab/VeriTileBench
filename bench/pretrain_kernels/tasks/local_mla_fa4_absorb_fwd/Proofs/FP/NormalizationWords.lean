import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (sixteen32 square32 normEpsilon inverse16)

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def normalizedGamma : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f810000

def keyWidth : FP.Value .fp32 := FP.Value.ofBits .fp32 0x44000000
def keySquareSum : FP.Value .fp32 := FP.Value.ofBits .fp32 0x48000000

def withKeyWidth (rest : Algebra Word) : Algebra Word :=
  { rest with literal := fun precision dtype x =>
      if x = 512.0 then store32 keyWidth else rest.literal precision dtype x }

theorem key_width_literal (rest : Algebra Word) (p : Option ComputeDType) (d : FloatDType) :
    (withKeyWidth rest).literal p d 512.0 = store32 keyWidth := if_pos rfl

theorem model_key_width (rest : Algebra Word) (p : Option ComputeDType) :
    (NonAbsorbWideScore.model (NonAbsorbWideScore.witnessRest (withKeyWidth rest))).literal
      p .real 512.0 = store32 keyWidth := by
  simp [NonAbsorbWideScore.model, NonAbsorbWideScore.arithmetic,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FA4MLA.arithmetic, FA4MLA.elementary, NonAbsorbWideScore.elementary,
    NonAbsorbWideScore.literals, NonAbsorbWideScore.witnessRest,
    PermuteProbabilityPair.model, PermutePair.profile, zero32, withKeyWidth] <;> norm_num

theorem widened_gamma :
    FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent = normalizedGamma ∧
    FP.mul .ieeeValue normalizedGamma one32 = normalizedGamma := by
  decide +kernel

/-- The fixed key input has 512 equal squared values before the mean. -/
theorem key_square_sum :
    (List.replicate 512 square32).foldl (FP.add .ieeeValue) zero32 = keySquareSum := by
  decide +kernel

theorem key_mean :
    FP.div .ieeeValue keySquareSum keyWidth = square32 ∧
    FP.add .ieeeValue square32 normEpsilon = square32 := by
  decide +kernel

theorem normalized_lane :
    FP.mul .ieeeValue sixteen32 inverse16 = one32 ∧
    FP.cast .bf16 .ieeeValue normalizedGamma =
      ScoreWitness.keyLatent := by
  decide +kernel

#axiomsClean key_width_literal
#axiomsClean model_key_width
#axiomsClean widened_gamma
#axiomsClean key_square_sum
#axiomsClean key_mean
#axiomsClean normalized_lane
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords
