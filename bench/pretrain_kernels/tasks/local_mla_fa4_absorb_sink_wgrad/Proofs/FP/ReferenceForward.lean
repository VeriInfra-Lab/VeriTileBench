import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceAttentionSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceAttentionSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceAttentionSource.Normalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferenceForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32 negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp oldCausalWord originalScorePorts)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_sink_fwd.Model (before_key_width)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (covered concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceAttentionSource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 27500
set_option maxHeartbeats 15000000

abbrev Words (s : State Word) := MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)

private abbrev prepNames := ReferencePreparationSource.names

private theorem port {s : State Word} {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (same : names.regions r = prepNames.regions r) (known : MemoryAs s r n word) :
    MemoryAs (relabel names.symm (relabel prepNames s)) r n word :=
  source_memory (names := names) same (target_memory (names := prepNames) rfl known)

private theorem prepared {s : State Word} (known : Prepared "" s) :
    Prepared "" (relabel names.symm (relabel prepNames s)) :=
  ⟨port (by decide +kernel) known.tokens, port (by decide +kernel) known.queryWeight,
   port (by decide +kernel) known.queryGain, port (by decide +kernel) known.queryHeads,
   port (by decide +kernel) known.keyWeight, port (by decide +kernel) known.keyGain,
   port (by decide +kernel) known.keyHeads, port (by decide +kernel) known.outputWeight⟩

private theorem capacities :
    ∀ r n, (r,n) ∈ originalScorePorts → n ≤ sourceBounds local_mla_fa4_nonabsorb_sink_fwd.ScoreSource.originalScoreNames former r :=
  covered (by decide +kernel)

private theorem score_source :
    slice local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody 283 24 =
      slice donorBody 283 24 := rfl

private theorem numeric_layout :
    slice donorBody 99 184 ++ (slice donorBody 283 24 ++ slice donorBody 307 21) =
      slice donorBody 99 229 := rfl

private theorem layout (p : List ComputeStmt) :
    slice p 99 114 ++ (slice p 213 94 ++ slice p 307 21) = slice p 99 229 := by
  unfold slice
  rw [← List.drop_drop (i := 94) (j := 213), ← List.take_add,
    ← List.drop_drop (i := 114) (j := 99), ← List.take_add]

attribute [local irreducible] local_mla_fa4_absorb_sink_dsink.Kernels.original in
private theorem numeric (rest : Algebra Word) (s : State Word) (input : Prepared "" s)
    (mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)))
    (sink : MemoryAs s "vto_copy_18" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16)) :
    ∃ t, Trace (arithmetic rest) former (slice donorBody 99 229) s t ∧ Words t := by
  let M := arithmetic rest
  let configured := withKeyWidth (before_key_width (withBf16Sums rest))
  obtain ⟨a, prep, ready⟩ := local_mla_fa4_absorb_sink_dsink.ReferenceAttentionInput.execute
    (withBf16Sums rest) s input mask
  have headRun : Trace M former (slice donorBody 99 184) s a := by
    exact Eq.mp (congrArg (fun op => Trace op former (slice donorBody 99 184) s a)
      (ReferencePrepared.backend_agreement rest)) prep
  obtain ⟨b, scoreRun, scores, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution.originalScore configured former a capacities
    ready.rotatedQuery ready.rotatedKey ready.masked ready.query ready.heads
  have score : Trace M former (slice donorBody 283 24) a b := by
    exact Eq.mp (congrArg (fun op => Trace op former (slice donorBody 283 24) a b)
      (ReferencePrepared.backend_agreement rest)) (pin scoreRun score_source)
  obtain ⟨t, normRun, words⟩ := local_mla_fa4_absorb_sink_dsink.ReferenceProbabilities.execute
    (withBf16Sums (withKeyWidth rest)) b scores (keep (headRun.concat score) (by decide +kernel) sink)
  have norm : Trace M former (slice donorBody 307 21) b t := by
    exact Eq.mp (congrArg (fun op => Trace op former (slice donorBody 307 21) b t)
      (local_mla_fa4_absorb_sink_dsink.ReferenceOutput.normalization_backend (withKeyWidth rest))) normRun
  exact ⟨t, pin (headRun.concat (score.concat norm)) numeric_layout, words⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 328) s t ∧ Words t := by
  let M := arithmetic rest
  obtain ⟨p, setup, known, mask, sinkWords⟩ := ReferencePrepared.execute rest s inputs sink
  let a := relabel prepNames p
  obtain ⟨t, ran, words⟩ := numeric rest (relabel names.symm a) (prepared known)
    (port (by decide +kernel) mask) (port (by decide +kernel) sinkWords)
  have bindings := join ReferenceAttentionSource.Projection.correspondence
    (join ReferenceAttentionSource.Scores.correspondence ReferenceAttentionSource.Normalization.correspondence)
  have caps := append (ReferenceAttentionSource.Projection.bounded M)
    (append (ReferenceAttentionSource.Scores.bounded M) (ReferenceAttentionSource.Normalization.bounded M))
  have exactCode : ProgramCorrespondence names (slice donorBody 99 229) (slice targetBody 99 229) := by
    rw [← layout donorBody, ← layout targetBody]
    exact bindings
  have valid : Transfers M former (sourceBounds names limits) (slice donorBody 99 229) := by
    rw [← layout donorBody]
    exact caps
  have forward := transfer M _ _ a t exactCode valid ran
  exact ⟨relabel names t, concatenate_prefix (body := targetBody) (offset := 99) (count := 229) setup forward,
    target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferenceForward
