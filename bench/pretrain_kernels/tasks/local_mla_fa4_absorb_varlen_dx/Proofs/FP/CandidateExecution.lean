import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradients
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open FullCandidateRotation (finite_keep)
open AdjointModel (machine profile)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 23000000

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody

private theorem complete_tail : (body.drop 941).take 304 = body.drop 941 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  let configured := profile rest
  have divisor : (machine rest).literal (some .fp32) .real 512.0 = store32 keyWidth :=
    AdjointModel.literal_key_width rest _
  obtain ⟨a, stem, initialized⟩ := CandidateEarlySetup.execute (withLog configured) s inputs gradient divisor
  obtain ⟨b, gradientRun, gradients⟩ := CandidateGradients.execute configured a initialized
  obtain ⟨t, tail, word⟩ := CandidateGradientTail.execute rest b gradients
    (FullCandidateStem.keep_saved gradientRun initialized.projection.saved (by decide +kernel))
    (keep gradientRun (by decide +kernel) initialized.projection.keyHeads)
    (finite_keep gradientRun (by decide +kernel) initialized.projection.sine)
    (finite_keep gradientRun (by decide +kernel) initialized.projection.cosine)
  have through := concatenate_prefix (body := body) (offset := 346) (count := 595) stem gradientRun
  exact ⟨t, concatenate_tail (body := body) (offset := 941) through (pin tail complete_tail), word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateExecution
