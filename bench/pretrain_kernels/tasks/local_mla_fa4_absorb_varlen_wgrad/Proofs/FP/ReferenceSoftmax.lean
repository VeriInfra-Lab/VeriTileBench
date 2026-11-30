import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferencePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceProjectedTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceProjectedSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceProjectedSource.Attention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceSoftmax

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open ReferenceProjectedSource (names donor target former limits slice join)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

private theorem source_layout :
    slice donor 195 114 ++ slice donor 309 115 = slice donor 195 229 := rfl

private theorem target_layout :
    slice target 182 114 ++ slice target 296 115 = slice target 182 229 := rfl

private theorem source_binding : ProgramCorrespondence names (slice donor 195 229) (slice target 182 229) :=
  source_layout ▸ target_layout ▸ join ReferenceProjectedSource.Projection.correspondence
    ReferenceProjectedSource.Attention.correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 195 229) :=
  source_layout ▸ append (ReferenceProjectedSource.Projection.bounded M) (ReferenceProjectedSource.Attention.bounded M)

private theorem atSource {s : State Word} (ready : ReferencePrepared.Ready s) : Prepared "" (relabel names.symm s) :=
  ⟨source_memory (names := names) rfl ready.weights.tokens,
    source_memory (names := names) rfl ready.weights.queryWeight,
    source_memory (names := names) rfl ready.weights.queryGain,
    source_memory (names := names) rfl ready.weights.queryHeads,
    source_memory (names := names) rfl ready.weights.keyWeight,
    source_memory (names := names) rfl ready.weights.keyGain,
    source_memory (names := names) (by decide +kernel) ready.keyHeads,
    source_memory (names := names) rfl ready.outputWeight⟩

private theorem first_angle (i : Nat) :
    local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceAnglesRun.firstRow Bool.false i = zero32 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (ready : ReferencePrepared.Ready s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits (slice target 182 229) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let M := backend rest
  let seed := relabel names.symm s
  obtain ⟨t, ran, observed⟩ := ReferenceProjectedTrace.execute rest seed divisor (atSource ready)
    (fun i live => by simpa only [first_angle] using
      (source_memory (names := names) (source := "vto_copy_17") (by decide +kernel) ready.cosine i live))
    (fun i live => by simpa only [first_angle] using
      (source_memory (names := names) (source := "vto_copy_18") (by decide +kernel) ready.sine i live))
    (source_memory (names := names) rfl ready.mask)
  have safe := trace M former (sourceBounds names limits) _ (bounds M) seed ran.safe
  have word := relabel_mem names t "vsoftmax" 0
  rw [show names.regions "vsoftmax" = "vsoftmax" by decide +kernel] at word
  exact ⟨relabel names t, source_binding.transfer_trace M limits s t ran.ran safe, word.trans observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceSoftmax
