import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.Preparation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.InitialCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.OutputAndSink
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.KeyWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceFrontSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceFrontSource.Softmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs Projected)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9600000
attribute [local irreducible] Transfers

private abbrev prep := ReferencePreparationSource.names
private abbrev names := ReferenceFrontSource.names
private abbrev former := ReferenceFrontSource.former
private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem prepare_layout :
    slice body 0 70 ++ (slice body 70 15 ++ (slice body 85 9 ++ slice body 94 5)) =
      body.take 99 := rfl

private theorem prepare_run (M : Algebra Word) (s t : State Word)
    (ran : Trace M ProjectionBoundary.limits Preparation.referenceCode (relabel prep.symm s) t) :
    Trace M limits (body.take 99) s (relabel prep t) := by
  open ReferencePreparationSource in
    rw [← prepare_layout]
    exact transfer M _ _ s t
      (join InitialCasts.correspondence (join OutputAndSink.correspondence
        (join Mask.correspondence KeyWeights.correspondence)))
      (append (InitialCasts.bounded M) (append (OutputAndSink.bounded M)
        (append (Mask.bounded M) (KeyWeights.bounded M)))) ran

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

private theorem ready_port {s : State Word} {old before : RegionName} {n : Nat} {w : Nat → Cell Word}
    (same : names.regions old = prep.regions before) (word : MemoryAs s before n w) :
    MemoryAs (relabel names.symm (relabel prep s)) old n w :=
  source_memory (names := names) same (target_memory (names := prep) rfl word)

private theorem prepared {s : State Word} (input : Projected "" s) :
    Projected "" (relabel names.symm (relabel prep s)) :=
  ⟨ready_port (by decide +kernel) input.tokens,
   ready_port (by decide +kernel) input.queryProjection,
   ready_port (by decide +kernel) input.queryGamma,
   ready_port (by decide +kernel) input.queryHeads,
   ready_port (by decide +kernel) input.keyProjection,
   ready_port (by decide +kernel) input.keyGamma,
   ready_port (by decide +kernel) input.keyHeads,
   ready_port (by decide +kernel) input.outputWeights⟩

private abbrev absorbLimits := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev absorbCode := slice local_mla_fa4_absorb_sink_dsink.SourceLayout.original 307 21
private def softmaxPorts : List RegionName := ["vadd_6", "vto_copy_18", "vcat_4", "vto_copy_23", "vsoftmax"]

private theorem capacity (r : RegionName) (present : r ∈ softmaxPorts) :
    absorbLimits r = former r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    softmaxPorts.all (fun q => decide (absorbLimits q = former q)) = Bool.true) r present)

private theorem probability_caps (M : Algebra Word) : Transfers M absorbLimits former absorbCode := by
  prove_bound_transfer capacity

private theorem probability_source : absorbCode = slice ReferenceFrontSource.donorBody 307 21 := rfl

private theorem undo (ren : Renaming) (s : State Word) : relabel ren.symm (relabel ren s) = s := by
  have twice : ren.symm.symm = ren := by cases ren; simp only [Renaming.symm, Equiv.symm_symm]
  have cancel := relabel_inverse ren.symm s
  rwa [twice] at cancel

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (body.take 328) s t ∧
      MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32) := by
  let M := backend rest
  obtain ⟨p, init, data, sink, mask⟩ :=
    Preparation.original (withBf16Sums rest) (relabel prep.symm s) (normalize_input input)
  have initial : Trace M ProjectionBoundary.limits Preparation.referenceCode (relabel prep.symm s) p :=
    Eq.mp (congrArg (fun m => Trace m ProjectionBoundary.limits Preparation.referenceCode (relabel prep.symm s) p)
      (normalization_backend rest)) init
  let a := relabel prep p
  have first := prepare_run M s p initial
  obtain ⟨b, attention, scores, savedSink⟩ :=
    local_mla_fa4_nonabsorb_sink_dsink.ReferenceAttention.execute rest (relabel names.symm a)
      (prepared data) (ready_port (by decide +kernel) mask) (ready_port (by decide +kernel) sink)
  let c := relabel names b
  have attended := ReferenceFrontSource.Attention.transport M a b attention
  obtain ⟨t, rows, probabilities⟩ :=
    local_mla_fa4_absorb_sink_dsink.ReferenceProbabilities.execute (withBf16Sums rest) b scores savedSink
  have numerical : Trace M absorbLimits absorbCode b t :=
    Eq.mp (congrArg (fun m => Trace m absorbLimits absorbCode b t)
      (normalization_backend rest)) rows
  have transferred : Trace M former absorbCode b t :=
    ⟨numerical.ran, trace M absorbLimits former _ (probability_caps M) b numerical.safe⟩
  have donor : Trace M former (slice ReferenceFrontSource.donorBody 307 21) (relabel names.symm c) t :=
    (undo names b).symm ▸ (probability_source ▸ transferred)
  have normalized := ReferenceFrontSource.Softmax.transport M c t donor
  have withScores := concatenate_prefix (body := body) (offset := 99) (count := 208) first attended
  exact ⟨relabel names t, concatenate_prefix (body := body) (offset := 307) (count := 21) withScores normalized,
    target_memory (names := names) (source := "vsoftmax") (by decide +kernel) probabilities⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceForward
