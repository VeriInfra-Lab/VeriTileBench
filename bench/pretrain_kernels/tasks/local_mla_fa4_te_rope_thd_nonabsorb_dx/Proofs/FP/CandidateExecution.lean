import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_varlen_dx.CandidateTail (segmentConfiguration same_machine)

noncomputable section
set_option maxRecDepth 43200
set_option maxHeartbeats 16000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := BufferBounds.bounds


attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) bounds body s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := withBf16Add (segmentConfiguration rest)
  obtain ⟨a, old, projected⟩ := local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateProjected.execute cfg s input
  obtain ⟨b, rotary, q, k, coefficients⟩ := CandidateRotary.execute cfg a projected.query projected.key
  have start := old
  have through311 : Trace (machine rest) bounds (body.take 311) s b := by
    rw [← same_machine rest]
    exact concatenate_prefix (body := body) (offset := 186) (count := 125) start rotary
  have ready : local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateProjected.Result b :=
    ⟨keep rotary (by decide +kernel) projected.query, keep rotary (by decide +kernel) projected.key,
      keep rotary (by decide +kernel) projected.norm, keep rotary (by decide +kernel) projected.heads,
      keep rotary (by decide +kernel) projected.output,
      local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateProjected.keep_saved rotary (by decide +kernel) projected.saved⟩
  obtain ⟨t, oldTail, word⟩ := local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateTail.execute rest b ready q k coefficients
    (keep through311 (by decide +kernel) gradient)
  have last := oldTail
  exact ⟨t, concatenate_tail (body := body) (offset := 311) through311 last, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateExecution
