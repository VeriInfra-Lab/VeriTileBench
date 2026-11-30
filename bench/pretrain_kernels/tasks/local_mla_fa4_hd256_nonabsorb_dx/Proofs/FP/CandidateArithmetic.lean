import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateArithmetic
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (normalization_backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest model)
noncomputable section

abbrev dotRest (rest : Algebra Word) := withBf16Add rest
abbrev backwardRest (rest : Algebra Word) := withBf16Sums (withKeyWidth (withLog rest))
abbrev forwardRest (rest : Algebra Word) := literalRest (withBf16Add (backwardRest rest))
abbrev backend (rest : Algebra Word) := local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend (dotRest rest)

theorem backward_model (rest : Algebra Word) :
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward.backend (backwardRest rest) = backend rest := by
  change model (withBf16Add (backwardRest rest)) =
    local_mla_fa4_absorb_sink_dsink.ReferenceOutput.backend (withKeyWidth (withLog (withBf16Add rest)))
  rw [← normalization_backend]
  rfl

theorem forward_model (rest : Algebra Word) :
    CandidateForward.backend (forwardRest rest) = backend rest := backward_model rest

#axiomsClean forward_model
#axiomsClean backward_model
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateArithmetic
