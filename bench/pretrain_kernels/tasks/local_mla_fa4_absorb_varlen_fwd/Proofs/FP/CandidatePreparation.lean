import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateStem
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidatePreparation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open QueryHeadWords (HeadZeros)
open BufferBounds (bounds)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000

private abbrev body := Kernels.candidate.surfaceBody

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds (body.take 320) s t ∧ CandidateStem.Projected t ∧
      HeadZeros t "candidate_vcat_4" 8192 64 ∧ ZeroMemory t "candidate_vcat_5" 64 := by
  obtain ⟨a, stem, data⟩ := CandidateStem.execute rest s divisor input
  obtain ⟨t, rotation, qZero, kZero⟩ := CandidateRotation.execute rest a data.query
    (fun i hi => data.latent i (hi.trans (by decide))) data.cosine data.sine
  exact ⟨t, concatenate_prefix (body := body) (offset := 250) (count := 70) stem rotation,
    ⟨keep rotation (by decide +kernel) data.query, keep rotation (by decide +kernel) data.latent,
      keep rotation (by decide +kernel) data.normalized, keep rotation (by decide +kernel) data.keyHeads,
      keep rotation (by decide +kernel) data.outputWeight,
      keep rotation (by decide +kernel) data.cosine, keep rotation (by decide +kernel) data.sine⟩,
    qZero, kZero⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidatePreparation
