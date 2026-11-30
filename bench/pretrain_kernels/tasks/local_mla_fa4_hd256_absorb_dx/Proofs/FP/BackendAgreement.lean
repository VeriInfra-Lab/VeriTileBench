import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.BackendAgreement

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open Arithmetic (withBf16Add withBf16Negate)

noncomputable section
set_option maxRecDepth 20000

/-- The two presentations install the same float operations and constants. -/
theorem candidate_models (rest : Algebra Word) :
    local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp.backend rest =
      local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend rest := by
  change
    local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums (withLog rest)) =
      local_mla_fa4_absorb_sink_dsink.ReferenceOutput.backend (withKeyWidth (withLog rest))
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  rfl

abbrev candidate (rest : Algebra Word) :=
  local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend
    (withBf16Add (withBf16Negate (GradientModel.withLiterals rest)))

theorem gradient_model (rest : Algebra Word) : GradientModel.candidate rest = candidate rest :=
  candidate_models (withBf16Add (withBf16Negate (GradientModel.withLiterals rest)))

#axiomsClean candidate_models
#axiomsClean gradient_model
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.BackendAgreement
