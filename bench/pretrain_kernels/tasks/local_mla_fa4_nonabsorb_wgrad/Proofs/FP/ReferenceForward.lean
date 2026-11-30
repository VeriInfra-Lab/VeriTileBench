import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.Preparation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceSetupSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceSetupSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceSetupSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceSetupSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.ReferenceForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding arithmetic
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (normalization_backend)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs Projected)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000

private abbrev prep := ReferenceSetupSource.names
private abbrev names := ReferenceFrontSource.names
private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

private theorem preparation_layout :
    slice body 0 70 ++ (slice body 70 5 ++ (slice body 75 9 ++ slice body 84 5)) =
      body.take 89 := rfl

private theorem prepare_run (M : Algebra Word) (s t : State Word)
    (ran : Trace M ReferenceSetupSource.former Preparation.referenceCode (relabel prep.symm s) t) :
    Trace M limits (body.take 89) s (relabel prep t) := by
  open ReferenceSetupSource in
    rw [← preparation_layout]
    exact transfer M _ _ s t
      (join Initial.correspondence (join Output.correspondence (join Mask.correspondence Key.correspondence)))
      (append (Initial.bounded M) (append (Output.bounded M) (append (Mask.bounded M) (Key.bounded M)))) ran

private theorem normalize_input {s : State Word} (input : Inputs s) : Inputs (relabel prep.symm s) :=
  ⟨source_memory (names := prep) (by decide +kernel) input.tokens,
   source_memory (names := prep) (by decide +kernel) input.queryProjection,
   source_memory (names := prep) (by decide +kernel) input.queryGamma,
   source_memory (names := prep) (by decide +kernel) input.queryHeads,
   source_memory (names := prep) (by decide +kernel) input.keyProjection,
   source_memory (names := prep) (by decide +kernel) input.keyGamma,
   source_memory (names := prep) (by decide +kernel) input.keyHeads,
   source_memory (names := prep) (by decide +kernel) input.outputWeights,
   source_memory (names := prep) (by decide +kernel) input.sink⟩

private theorem prepare_port {s : State Word} {old before : RegionName} {n : Nat} {w : Nat → Cell Word}
    (same : names.regions old = prep.regions before) (word : MemoryAs s before n w) :
    MemoryAs (relabel names.symm (relabel prep s)) old n w :=
  source_memory (names := names) same (target_memory (names := prep) rfl word)

private theorem front_layout (program : List ComputeStmt) :
    slice program 89 111 ++ (slice program 200 55 ++ slice program 255 58) = slice program 89 224 := by
  unfold slice
  rw [← List.drop_drop (i := 55) (j := 200), ← List.take_add]
  rw [← List.drop_drop (i := 111) (j := 89), ← List.take_add]

private theorem transfer_front (M : Algebra Word) (s t : State Word)
    (ran : Trace M ReferenceFrontSource.former (slice ReferenceFrontSource.donorBody 89 224)
      (relabel names.symm s) t) :
    Trace M limits (slice body 89 224) s (relabel names t) := by
  open ReferenceFrontSource in
    exact transfer M _ _ s t
      (front_layout donorBody ▸ front_layout body ▸ join Projection.correspondence
        (join Rotary.correspondence Attention.correspondence))
      (front_layout donorBody ▸ append (Projection.bounded M) (append (Rotary.bounded M) (Attention.bounded M)))
      ran

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (body.take 313) s t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) := by
  let M := arithmetic rest
  let cfg := projectionRest (literalRest (withBf16Sums (withKeyWidth rest)))
  obtain ⟨p, setup, data, mask⟩ := Preparation.original (withBf16Sums (withKeyWidth rest))
    (relabel prep.symm s) (normalize_input inputs)
  have setupRun : Trace M ReferenceSetupSource.former Preparation.referenceCode (relabel prep.symm s) p :=
    Eq.mp (congrArg (fun op => Trace op ReferenceSetupSource.former Preparation.referenceCode (relabel prep.symm s) p)
      (normalization_backend (withKeyWidth rest))) setup
  let a := relabel prep p
  let b := relabel names.symm a
  let bounds := ReferenceFrontSource.former
  obtain ⟨c, queryRun, input0, maskReady, query, keyWeights, keyNorm, keyHeads, outWeights⟩ :=
    original_chunk2 cfg bounds witness_fits b
      (prepare_port (by decide +kernel) data.tokens) (prepare_port (by decide +kernel) mask)
      (prepare_port (by decide +kernel) data.queryProjection) (prepare_port (by decide +kernel) data.queryGamma)
      (prepare_port (by decide +kernel) data.queryHeads) (prepare_port (by decide +kernel) data.keyProjection)
      (prepare_port (by decide +kernel) data.keyGamma) (prepare_port (by decide +kernel) data.keyHeads)
      (prepare_port (by decide +kernel) data.outputWeights)
  obtain ⟨d, keyRun, keyMask, savedQuery, key, values, savedWeights⟩ :=
    original_chunk3 cfg bounds witness_fits c input0 maskReady query keyWeights keyNorm keyHeads outWeights
  obtain ⟨e, rotaryRun, left, right, finalMask, finalQuery, finalValues, finalWeights⟩ :=
    original_chunk4 cfg bounds witness_fits d keyMask savedQuery key values savedWeights
  obtain ⟨f, attentionRun, _, probabilities, _⟩ :=
    original_chunk5 cfg bounds witness_fits e left right finalMask finalQuery finalValues finalWeights
  have donor : Trace M bounds (slice ReferenceFrontSource.donorBody 89 224) b f :=
    pin (queryRun.concat (keyRun.concat (rotaryRun.concat attentionRun))) (by
      simp only [List.append_assoc]
      rfl)
  exact ⟨relabel names f,
    concatenate_prefix (body := body) (offset := 89) (count := 224)
      (prepare_run M s p setupRun) (transfer_front M a f donor),
    target_memory (names := names) (source := "vsoftmax") (by decide +kernel) probabilities⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.ReferenceForward
