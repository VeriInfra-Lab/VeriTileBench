import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.ReferenceRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.CandidatePrefixRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.CandidateCastRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fp32mm_fwd.Proofs.FP.OutputProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf nan16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.WitnessInput.bounds
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

namespace CandidateExecution

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)
private abbrev source := Kernels.candidate.surfaceBody

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrelude.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds source s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨p, first, data⟩ := prefix_run rest s input sink
  obtain ⟨a, ra, keys⟩ := widen_keys rest p data.keys
  have zero := EpilogueFrame.region ra (by decide +kernel) data.zero
  obtain ⟨b, rb, hb, _⟩ := HeadRun.execute (primitive rest) bounds a
    (fun g l => zero _ (by have hg := g.isLt; have hl := l.isLt; omega))
    keys (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, rc, hc⟩ := narrow_heads rest b hb
  obtain ⟨d, rd, _, out⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd.OutputProjection.runOutputCandidate76
      (primitive rest) bounds c hc
      (EpilogueFrame.region (ra.concat (rb.concat rc)) (by decide +kernel) data.weights)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, re, word⟩ := store_output rest d out
  have p520 := concatenate_prefix (body := source) first ra
  have p524 := concatenate_prefix (body := source) p520 rb
  have p529 := concatenate_prefix (body := source) p524 rc
  have p537 := concatenate_prefix (body := source) p529 rd
  exact ⟨t, concatenate_tail (body := source) p537 re, word⟩

#axiomsClean execute

end CandidateExecution

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fp32mm_fwd
