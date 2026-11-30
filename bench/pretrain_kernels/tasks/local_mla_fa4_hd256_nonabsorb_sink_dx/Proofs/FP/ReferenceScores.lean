import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.OriginalForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore hiding bounds
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32 positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (OriginalForward.backend rest) WitnessInput.bounds (Kernels.original.surfaceBody.take 307)
      (job.initial WitnessInput.sample) t ∧
      MemoryAs t "vadd_6" 262144 (fun _ => bf positiveInf16) ∧
      MemoryAs t "vto_copy_14" 8 (fun _ => bf local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkLogits.negativeInf16) := by
  let s := job.initial WitnessInput.sample
  have prepared : local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix.Input s := by
    constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)
  obtain ⟨t, initialRun, view, _, logits⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.OriginalScores.ready rest s prepared
  exact ⟨t, OriginalForward.transport initialRun, logits, view.sinkLogits⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceScores
