import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.InitialProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.HeadWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.SinkScale
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.SinkCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceSink
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferencePrepared

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds arithmetic
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared region)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_fwd.Model (before_key_width sink_model)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (normalization_backend)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferencePreparationSource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

abbrev configured (rest : Algebra Word) := before_key_width (withBf16Sums rest)
abbrev operandModel (rest : Algebra Word) := witnessRest (withKeyWidth (configured rest))

theorem backend_agreement (rest : Algebra Word) :
    model (operandModel rest) = arithmetic rest :=
  (sink_model (withBf16Sums rest)).symm.trans (normalization_backend (withKeyWidth rest))

private theorem prepared_layout : donorBody.take 70 ++ slice donorBody 70 10 = donorBody.take 80 := rfl

private theorem weights_layout : donorBody.take 35 ++
    (slice donorBody 35 5 ++ (slice donorBody 40 5 ++ slice donorBody 45 25)) = donorBody.take 70 := rfl

private theorem scale_key_source : (ProjectionStep07.code "" 1048576).surfaceBody = slice donorBody 35 5 :=
  ProjectionStep07.original_source

private theorem scale_output_source : (widthOriginal8 524288).surfaceBody = slice donorBody 40 5 := rfl

private abbrev KeyWords (s : State Word) :=
  MemoryAs s "vmul_5" 1048576 (fun i => fp (FP.mul .ieeeValue
    (local_mla_fa4_absorb_fwd.WitnessInput.keyHeads i) projectionScale))

private theorem recover {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M former code s t) (unchanged : code.all (avoids r) = Bool.true)
    (known : MemoryAs t r n word) : MemoryAs s r n word :=
  fun i inside => (preserved M r i code unchanged s t ran.ran).symm.trans (known i inside)

attribute [local irreducible] ProjectionStep07.evaluate runOriginal8 in
private theorem scaled (rest : Algebra Word) (s a : State Word) (input : Inputs s)
    (ran : Trace (model (operandModel rest)) former (donorBody.take 70) s a) :
    KeyWords a ∧ MemoryAs a "vmul_6" 524288 (fun _ => fp zero32) := by
  let M := operandModel rest
  obtain ⟨b, first, after⟩ := split (pin ran weights_layout.symm)
  obtain ⟨c, keyRun, afterKey⟩ := split after
  obtain ⟨d, outRun, tail⟩ := split afterKey
  let key := ProjectionStep07.evaluate "" M 1048576 b
  let output := runOriginal8 M 524288 c
  have sameKey : key.val = c := Option.some.inj
    ((pin ⟨key.property, ProjectionStep07.safe "" M 1048576 b former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ scale_key_source).ran.symm.trans keyRun.ran)
  have sameOutput : output.val = d := Option.some.inj
    ((pin ⟨output.property, safeOriginal8 M 524288 c former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ scale_output_source).ran.symm.trans outRun.ran)
  have keyWords := ProjectionStep07.words "" M 1048576 b (by decide)
    (keep first (by decide +kernel) input.projK)
  have outputWords := stageWordsOriginal8 M 524288 c (by decide)
    (keep (first.concat keyRun) (by decide +kernel) input.wo)
  exact ⟨keep (outRun.concat tail) (by decide +kernel) (sameKey ▸ keyWords),
    keep tail (by decide +kernel) (sameOutput ▸ outputWords)⟩

private theorem output_source : (widthOriginal15 524288).surfaceBody = slice donorBody 75 5 := rfl

private abbrev reordered := donorBody.take 70 ++
  (slice donorBody 75 5 ++ ((slice donorBody 80 5 ++ slice donorBody 94 5) ++
    (slice donorBody 85 9 ++ slice donorBody 70 5)))

attribute [local irreducible] ProjectionStep14.evaluate runOriginal15 in
/-- Execute the registered casts in the reference kernel's order. -/
private theorem prepared (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model (operandModel rest)) former reordered s t ∧ Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16) := by
  let M := operandModel rest
  obtain ⟨done, allRun, regs, _⟩ := local_mla_fa4_absorb_sink_dsink.InitialProjection.original
    (withKeyWidth (configured rest)) s input sinkInput
  obtain ⟨a, first, after⟩ := split (pin allRun prepared_layout.symm)
  obtain ⟨keyScaled, outScaled⟩ := scaled rest s a input first
  let b := runOriginal15 M 524288 a
  have outRun : Trace (model M) former (slice donorBody 75 5) a b.val :=
    pin ⟨b.property, safeOriginal15 M 524288 a former (by decide +kernel) (by decide) (by decide +kernel)⟩
      output_source
  have outWords := stageWordsOriginal15 M 524288 a (by decide) outScaled
  obtain ⟨sinkState, sinkRun, sinkWords⟩ := ReferenceSink.prepare rest b.val
    (keep (first.concat outRun) (by decide +kernel) sinkInput)
  obtain ⟨c, mask, maskWords⟩ := ReferenceSink.mask rest sinkState
  let key := ProjectionStep14.evaluate "" M 1048576 c
  have keyRun : Trace (model M) former (slice donorBody 70 5) c key.val :=
    pin ⟨key.property, ProjectionStep14.safe "" M 1048576 c former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ ProjectionStep14.original_source
  have keyWords := ProjectionStep14.words "" M 1048576 c (by decide)
    (keep (outRun.concat (sinkRun.concat mask)) (by decide +kernel) keyScaled)
  have afterInitial := outRun.concat (sinkRun.concat (mask.concat keyRun))
  exact ⟨key.val, first.concat afterInitial,
    ⟨keep afterInitial (by decide +kernel) (recover after (by decide +kernel) regs.tokens),
     keep afterInitial (by decide +kernel) (recover after (by decide +kernel) regs.queryWeight),
     keep afterInitial (by decide +kernel) (recover after (by decide +kernel) regs.queryGain),
     keep afterInitial (by decide +kernel) (recover after (by decide +kernel) regs.queryHeads),
     keep afterInitial (by decide +kernel) (recover after (by decide +kernel) regs.keyWeight),
     keep afterInitial (by decide +kernel) (recover after (by decide +kernel) regs.keyGain),
     keyWords, keep (sinkRun.concat (mask.concat keyRun)) (by decide +kernel) outWords⟩,
    keep keyRun (by decide +kernel) maskWords,
    keep (mask.concat keyRun) (by decide +kernel) sinkWords⟩

private theorem setup_layout :
    targetBody.take 70 ++ (slice targetBody 70 5 ++ ((slice targetBody 75 5 ++ slice targetBody 80 5) ++
      (slice targetBody 85 9 ++ slice targetBody 94 5))) = targetBody.take 99 := rfl

private theorem input_at_source {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) input.wq,
   source_memory (names := names) (by decide +kernel) input.gq,
   source_memory (names := names) (by decide +kernel) input.projQ,
   source_memory (names := names) (by decide +kernel) input.wk,
   source_memory (names := names) (by decide +kernel) input.gk,
   source_memory (names := names) (by decide +kernel) input.projK,
   source_memory (names := names) (by decide +kernel) input.wo,
   source_memory (names := names) (by decide +kernel) input.tokens⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ a, Trace (arithmetic rest) limits (targetBody.take 99) s (relabel names a) ∧ Prepared "" a ∧
      MemoryAs a "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) ∧
      MemoryAs a "vto_copy_18" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16) := by
  let M := arithmetic rest
  obtain ⟨a, ran, data⟩ := prepared rest (relabel names.symm s) (input_at_source input)
    (source_memory (names := names) (by decide +kernel) sinkInput)
  have numerical : Trace M former reordered (relabel names.symm s) a :=
    Eq.mp (congrArg (fun op => Trace op former reordered (relabel names.symm s) a) (backend_agreement rest)) ran
  have source := join ReferencePreparationSource.Initial.correspondence
    (join ReferencePreparationSource.Output.correspondence
      (join (join ReferencePreparationSource.SinkScale.correspondence ReferencePreparationSource.SinkCast.correspondence)
        (join ReferencePreparationSource.Mask.correspondence ReferencePreparationSource.HeadWeights.correspondence)))
  have caps := append (ReferencePreparationSource.Initial.bounded M)
    (append (ReferencePreparationSource.Output.bounded M)
      (append (append (ReferencePreparationSource.SinkScale.bounded M) (ReferencePreparationSource.SinkCast.bounded M))
        (append (ReferencePreparationSource.Mask.bounded M) (ReferencePreparationSource.HeadWeights.bounded M))))
  exact ⟨a, pin (transfer M _ _ s a source caps numerical) setup_layout, data⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferencePrepared
