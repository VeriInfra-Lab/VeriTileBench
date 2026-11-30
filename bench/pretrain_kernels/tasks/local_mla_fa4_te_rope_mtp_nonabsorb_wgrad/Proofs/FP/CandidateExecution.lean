import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_nonabsorb_wgrad.Proofs.FP.CandidateRotary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_wgrad.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_varlen_wgrad.CandidateActivation (machine)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 3600000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev oldBody := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Kernels.candidate.surfaceBody

private theorem same_bounds : local_mla_fa4_te_rope_thd_nonabsorb_wgrad.BufferBounds.bounds = bounds := rfl
private theorem same_projection : oldBody.take 186 = body.take 186 := rfl
private theorem same_backward : oldBody.drop 311 = body.drop 311 := rfl

attribute [local irreducible] Kernels.candidate local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) bounds body s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := withBf16Add rest
  obtain ⟨a, raw, projected⟩ := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateProjected.execute cfg s input
  have setup : Trace (backend cfg) bounds (body.take 186) s a := by
    rw [← same_bounds, ← same_projection]
    exact raw
  obtain ⟨b, rotated, q, k⟩ := CandidateRotary.execute cfg a projected.query projected.key
  have prep := concatenate_prefix (body := body) (offset := 186) (count := 125) setup rotated
  have retained : local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateProjected.Result b :=
    ⟨keep rotated (by decide +kernel) projected.query, keep rotated (by decide +kernel) projected.key,
      keep rotated (by decide +kernel) projected.norm, keep rotated (by decide +kernel) projected.heads,
      keep rotated (by decide +kernel) projected.output⟩
  obtain ⟨t, adjoints, word⟩ := local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateExecution.after_rotary rest b retained
    (keep prep (by decide +kernel) gradient) q k
  have tail : Trace (machine rest) bounds (body.drop 311) b t := by
    rw [← same_bounds, ← same_backward]
    exact adjoints
  exact ⟨t, concatenate_tail (body := body) (offset := 311) prep tail, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_wgrad.CandidateExecution
