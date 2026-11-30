import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.ReferenceScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.ReferenceAdjointSourceDerivative.Derivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceBackwardBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFirstDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.ReferenceMiddleSourceFirstDot.FirstDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.ReferenceDerivative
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

private theorem adjoint (op : Algebra Word) (s : State Word)
    (probabilities : MemoryAs s "vsoftmax" 262144 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic op) caps ((body.drop 313).take 46) s t ∧ t.mem "vmul_20" 0 = nan := by
  let names := ReferenceAdjointSourceDerivative.names
  let seed := relabel names.symm s
  obtain ⟨a, cast, _⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceProbabilityCast.execute op seed
    (source_memory (names := names) (source := "vsoftmax") (by decide +kernel) probabilities)
  obtain ⟨b, bridge⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceBackwardBridge.execute op a
  have before := cast.concat bridge
  have frame : ((ReferenceAdjointSourceDerivative.donorBody.drop 313).take 5 ++
      (ReferenceAdjointSourceDerivative.donorBody.drop 318).take 21).all (avoids "vsoftmax") = Bool.true := by decide +kernel
  have atZero : b.mem "vsoftmax" 0 = fp nan32 :=
    (preserved _ _ 0 _ frame seed b before.ran).trans
      ((source_memory (names := names) (source := "vsoftmax") (by decide +kernel) probabilities) 0 (by decide))
  obtain ⟨c, derivative, gradient⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceSoftmaxAdjoint.execute op b atZero
  obtain ⟨t, scale, word⟩ := local_mla_fa4_hd256_absorb_wgrad.ReferenceTailScale.execute op c gradient
  have trace := ReferenceAdjointSourceDerivative.Derivative.transport (arithmetic op) s t
    (pin (cast.concat (bridge.concat (derivative.concat scale))) (by rfl))
  have port : names.regions.symm "vmul_20" = "vmul_20" := by decide +kernel
  exact ⟨_, trace, (port ▸ relabel_mem names t "vmul_20" 0).trans word⟩

theorem execute (op : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (arithmetic op) caps (body.take 363) (job.initial WitnessInput.sample) t ∧
      t.mem "vbmm_4" 0 = nan := by
  obtain ⟨a, forward, probabilities⟩ := ReferenceScores.execute (literalRest (withBf16Sums (withKeyWidth op))) job
  have start : Trace (arithmetic op) caps (body.take 313) (job.initial WitnessInput.sample) a :=
    Eq.mp (congrArg (fun M => Trace M caps (body.take 313) _ a) (normalization_backend (withKeyWidth op))) forward
  obtain ⟨b, derived, bw⟩ := adjoint op a probabilities
  let names := ReferenceMiddleSourceFirstDot.names
  have source : (relabel names.symm b).mem "vmul_20" 0 = nan := by
    change b.mem (names.regions "vmul_20") 0 = nan
    exact (show names.regions "vmul_20" = "vmul_20" by decide +kernel) ▸ bw
  obtain ⟨t, dot, known⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceFirstDot.execute op (relabel names.symm b) source
  have finalRun := ReferenceMiddleSourceFirstDot.FirstDot.transport (arithmetic op) b t dot
  have port : names.regions.symm "vbmm_4" = "vbmm_4" := by decide +kernel
  refine ⟨_, ?_, (port ▸ relabel_mem names t "vbmm_4" 0).trans known⟩
  exact pin (start.concat (derived.concat finalRun)) (by rfl)

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.ReferenceDerivative
