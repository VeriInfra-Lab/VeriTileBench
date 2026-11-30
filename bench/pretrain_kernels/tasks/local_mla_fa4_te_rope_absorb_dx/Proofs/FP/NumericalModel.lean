import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferencePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateHeadInputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.NumericalModel
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
noncomputable section
abbrev base (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))
abbrev scoreOperand (rest : Algebra Word) := Models.referenceDonor (base rest)
abbrev rotaryOperand (rest : Algebra Word) := local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine.configured (withLog rest)
abbrev model (rest : Algebra Word) := Models.candidateBackend (rotaryOperand rest)

theorem reference (rest : Algebra Word) : ReferenceExecution.backend (withLiterals (withLog rest)) = model rest := rfl

theorem projected (rest : Algebra Word) : CandidateHeadInputs.model (Models.candidateSeed (rotaryOperand rest)) = model rest := rfl

private theorem log_profile (rest : Algebra Word) :
    withLog (Models.referenceDonor rest) = Models.referenceDonor (withLog rest) := by
  unfold withLog Models.referenceDonor Models.angles AngleWords.profile AngleWords.with_origin withSincos
  congr 1
  funext p op x
  cases op <;> first | rfl | (rename_i dtype; cases dtype <;> rfl)

private theorem log_base (rest : Algebra Word) : withLog (base rest) = base (withLog rest) := by
  unfold base withLog withBf16Negate withBf16Add withLiterals
  congr 1
  funext p op x
  cases op <;> first | rfl | (rename_i dtype; cases dtype <;> rfl)

theorem scores (rest : Algebra Word) : local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest) = model rest := by
  calc
    _ = arithmetic (withLog (scoreOperand rest)) :=
      local_mla_fa4_absorb_wgrad.ReferencePrepared.backend_agreement _
    _ = arithmetic (Models.referenceDonor (withLog (base rest))) := congrArg arithmetic (log_profile _)
    _ = Models.referenceBackend (withLog (base rest)) := Models.reference_donor _
    _ = model rest := by rw [log_base]; rfl

#axiomsClean reference
#axiomsClean projected
#axiomsClean scores
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.NumericalModel
