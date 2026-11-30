import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateBackward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.Models

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

private abbrev refLiteral := local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest
private abbrev candLiteral := local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest
private abbrev bfAdd := local_mla_fa4_hd256_absorb_dx.Arithmetic.withBf16Add

abbrev angles (rest : Algebra Word) := AngleWords.profile (withSincos rest)

abbrev referenceSeed (rest : Algebra Word) := projectionRest (refLiteral (withBf16Sums rest))
abbrev referenceBackend (rest : Algebra Word) := backend (withKeyWidth (referenceSeed rest))

abbrev candidateSeed (rest : Algebra Word) := projectionRest (candLiteral (bfAdd rest))
abbrev candidateBackend (rest : Algebra Word) := backend (withKeyWidth (candidateSeed rest))

abbrev referenceDonor (rest : Algebra Word) := angles rest
abbrev candidateDonor (rest : Algebra Word) := withKeyWidth (angles rest)

private theorem commute_unary (rest : Algebra Word) :
    witnessRest (withSincos rest) = withSincos (witnessRest rest) := by
  unfold witnessRest withSincos
  congr 1
  funext precision op arg
  cases op <;> rfl

theorem reference_donor (rest : Algebra Word) :
    local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities.arithmetic (referenceDonor rest) =
      referenceBackend rest := by
  apply congrArg model
  simp only [referenceDonor, referenceBackend, referenceSeed,
    local_mla_fa4_absorb_sink_dsink.ReferenceOutput.primitive,
    local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive,
    projectionRest, refLiteral, local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest, withBf16Sums, witnessRest, withKeyWidth, angles,
    AngleWords.profile, AngleWords.with_origin, withSincos]
  congr 1 with precision dtype x
  by_cases a : x = 512.0
  · subst x
    norm_num
  by_cases b : x = 0.5
  · subst x
    norm_num
  by_cases c : x = 0.02209708691207961
  · subst x
    norm_num
  simp [a, b, c]

theorem candidate_donor (rest : Algebra Word) :
    local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.backend (candidateDonor rest) =
      candidateBackend rest := by
  apply congrArg model
  simp only [candidateDonor, candidateBackend, candidateSeed,
    local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.configured,
    local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive,
    projectionRest, candLiteral, local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest, bfAdd, local_mla_fa4_hd256_absorb_dx.Arithmetic.withBf16Add,
    witnessRest, withKeyWidth, angles, AngleWords.profile, AngleWords.with_origin, withSincos]
  congr
  · funext precision dtype x
    by_cases a : x = 512.0
    · subst x
      norm_num
    by_cases b : x = 0.5
    · subst x
      norm_num
    by_cases c : x = 0.02209708691207961
    · subst x
      norm_num
    simp [a, b, c]
  · funext precision dtype op lhs rhs
    cases dtype <;> cases op <;> rfl

#axiomsClean reference_donor
#axiomsClean candidate_donor

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.Models
