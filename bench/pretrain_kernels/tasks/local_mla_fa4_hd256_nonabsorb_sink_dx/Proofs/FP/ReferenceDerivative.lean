import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceAdjointSourceDerivative.Derivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.SinkReferenceAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceDerivative
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (normalization_backend)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)


noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 11500000
private abbrev body := Kernels.original.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

theorem execute (op : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (arithmetic op) caps (body.take 383) (job.initial WitnessInput.sample) t ∧
      t.mem "vbmm_4" 0 = nan := by
  obtain ⟨a, forward, scores, sink⟩ := ReferenceScores.execute (withBf16Sums (withKeyWidth op)) job
  have start : Trace (arithmetic op) caps (body.take 307) (job.initial WitnessInput.sample) a :=
    Eq.mp (congrArg (fun M => Trace M caps (body.take 307) _ a) (normalization_backend (withKeyWidth op))) forward
  let names := ReferenceAdjointSourceDerivative.names
  obtain ⟨t, derived, known⟩ := local_mla_fa4_hd256_absorb_sink_dx.SinkReferenceAdjoint.execute op
    (relabel names.symm a)
    (source_memory (names := names) (source := "vadd_6") (by decide +kernel) scores)
    (source_memory (names := names) (source := "vto_copy_14") (by decide +kernel) sink)
  have finalRun := ReferenceAdjointSourceDerivative.Derivative.transport (arithmetic op) a t derived
  have port : names.regions.symm "vbmm_4" = "vbmm_4" := by decide +kernel
  refine ⟨_, ?_, (port ▸ relabel_mem names t "vbmm_4" 0).trans known⟩
  exact pin (start.concat finalRun) (by rfl)

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceDerivative
