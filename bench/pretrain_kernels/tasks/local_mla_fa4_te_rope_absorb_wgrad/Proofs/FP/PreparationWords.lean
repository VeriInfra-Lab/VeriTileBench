import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferencePreparationSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferencePreparationSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferencePreparationSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferencePreparationSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.PreparationWords

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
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
open local_mla_fa4_absorb_wgrad.ReferencePreparationSource (donorBody targetBody former limits names slice join transfer)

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


structure Early (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s (region "" "vto_copy") 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s (region "" "vto_copy_1") 256 (fun _ => bf one16)
  queryHeads : MemoryAs s (region "" "vto_copy_2") 393216 (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s (region "" "vto_copy_3") 294912 (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s (region "" "vto_copy_4") 512 (fun _ => bf ScoreWitness.keyLatent)
  outputWeight : MemoryAs s (region "" "vto_copy_6") 524288 (fun _ => bf plus16)
  rawKey : KeyWords s

abbrev front := donorBody.take 70 ++ slice donorBody 75 5
abbrev late := slice donorBody 80 9 ++ slice donorBody 70 5

attribute [local irreducible] runOriginal15 in
theorem initial (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model (operandModel rest)) former front s t ∧ Early t := by
  let M := operandModel rest
  obtain ⟨done, allRun, regs⟩ := local_mla_fa4_absorb_fwd.ProjectionOriginal.execute
    (withKeyWidth (configured rest)) s input
  obtain ⟨a, first, after⟩ := split (pin allRun prepared_layout.symm)
  obtain ⟨keyScaled, outScaled⟩ := scaled rest s a input first
  let b := runOriginal15 M 524288 a
  have run : Trace (model M) former (slice donorBody 75 5) a b.val :=
    pin ⟨b.property, safeOriginal15 M 524288 a former (by decide +kernel) (by decide) (by decide +kernel)⟩ output_source
  have weights := stageWordsOriginal15 M 524288 a (by decide) outScaled
  exact ⟨b.val, first.concat run, ⟨keep run (by decide +kernel) (recover after (by decide +kernel) regs.tokens),
    keep run (by decide +kernel) (recover after (by decide +kernel) regs.queryWeight),
    keep run (by decide +kernel) (recover after (by decide +kernel) regs.queryGain),
    keep run (by decide +kernel) (recover after (by decide +kernel) regs.queryHeads),
    keep run (by decide +kernel) (recover after (by decide +kernel) regs.keyWeight),
    keep run (by decide +kernel) (recover after (by decide +kernel) regs.keyGain),
    weights, keep run (by decide +kernel) keyScaled⟩⟩

attribute [local irreducible] ProjectionStep14.evaluate in
theorem afterAngles (rest : Algebra Word) (s : State Word) (early : Early s) :
    ∃ t, Trace (model (operandModel rest)) former late s t ∧ Prepared "" t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  let M := operandModel rest
  obtain ⟨c, mask, maskWords, _⟩ := local_mla_fa4_absorb_fwd.OriginalMask.execute (configured rest) s
  let key := ProjectionStep14.evaluate "" M 1048576 c
  have cast : Trace (model M) former (slice donorBody 70 5) c key.val :=
    pin ⟨key.property, ProjectionStep14.safe "" M 1048576 c former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ ProjectionStep14.original_source
  have keyWords := ProjectionStep14.words "" M 1048576 c (by decide) (keep mask (by decide +kernel) early.rawKey)
  have ran := mask.concat cast
  exact ⟨key.val, ran, ⟨keep ran (by decide +kernel) early.tokens,
    keep ran (by decide +kernel) early.queryWeight,
    keep ran (by decide +kernel) early.queryGain,
    keep ran (by decide +kernel) early.queryHeads,
    keep ran (by decide +kernel) early.keyWeight,
    keep ran (by decide +kernel) early.keyGain,
    keyWords, keep ran (by decide +kernel) early.outputWeight⟩, keep cast (by decide +kernel) maskWords⟩
#axiomsClean initial
#axiomsClean afterAngles
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.PreparationWords
