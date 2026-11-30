import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRotaryGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open CandidateScoreSource (body limits slice)
open CandidateProjections (keep)

noncomputable section
set_option maxRecDepth 28500
set_option maxHeartbeats 10000000

private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))

abbrev backend (rest : Algebra Word) := CandidateScores.backend (configured rest)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, forward, saved⟩ := CandidateForward.execute (configured rest) s inputs gradient
  obtain ⟨b, adjoints, joined, packed, coefficients⟩ := CandidateBackward.execute (configured rest) a saved
  obtain ⟨c, rotated, completed⟩ := CandidateRotaryGradient.execute (withLiterals rest) b joined coefficients
  have beforeTail := CandidateBackward.preserveSaved rotated (by decide +kernel) packed
  obtain ⟨t, tail, result⟩ := CandidateGradientTail.execute rest c beforeTail
    ⟨completed.heads, completed.key, completed.query⟩
  have applied := concatenate_prefix (body := body) (offset := 426) (count := 261) forward adjoints
  have throughRotary := concatenate_prefix (body := body) (offset := 687) (count := 124) applied rotated
  exact ⟨t, concatenate_tail (body := body) (offset := 811) throughRotary tail, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateExecution
