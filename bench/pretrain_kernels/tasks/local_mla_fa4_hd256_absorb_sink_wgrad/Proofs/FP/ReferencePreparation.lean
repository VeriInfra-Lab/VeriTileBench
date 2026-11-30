import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSink
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ProjectionStep14
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest projectionScale oldCausalWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore
  (widthOriginal15 runOriginal15 safeOriginal15 stageWordsOriginal15)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_absorb_sink_dsink
open local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 19000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev keyWeightWords (s : State Word) :=
  MemoryAs s "vto_copy_18" 1835008
    (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
private abbrev outputWeight (s : State Word) := MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)
private abbrev sinkWord (s : State Word) := MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)
private abbrev mask (s : State Word) := MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))

structure Ready (s : State Word) : Prop where
  prepared : ReferencePrefix.Prepared s
  keys : keyWeightWords s
  output : outputWeight s
  sink : sinkWord s
  mask : mask s

private def outputNames : Renaming :=
  Renaming.registerOnly ((Equiv.swap "r15_z" "r14_z").trans (Equiv.swap "r15_value" "r14_value"))

private def keyNames : Renaming :=
  ⟨(Equiv.swap "r14_z" "r19_z").trans (Equiv.swap "r14_value" "r19_value"),
    Equiv.swap ("vto_copy_5" : RegionName) "vto_copy_18"⟩

private theorem output_source :
    ProgramCorrespondence outputNames (widthOriginal15 1048576).surfaceBody (slice 70 5) := by
  prove_register_correspondence

private theorem key_source :
    ProgramCorrespondence keyNames (ProjectionStep14.code "" 1835008).surfaceBody (slice 94 5) := by
  prove_register_correspondence

attribute [local irreducible] relabel runOriginal15 Kernels.original in
theorem output (rest : Algebra Word) (s : State Word)
    (raw : MemoryAs s "vmul_6" 1048576 (fun _ => fp zero32)) :
    ∃ t, Trace (model rest) limits (slice 70 5) s t ∧ outputWeight t := by
  let seed := relabel outputNames.symm s
  let M := witnessRest (literalRest rest)
  let t := runOriginal15 M 1048576 seed
  have ran : Trace (model rest) (sourceBounds outputNames limits)
      (widthOriginal15 1048576).surfaceBody seed t.val :=
    ⟨t.property, safeOriginal15 M 1048576 seed _
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have words := stageWordsOriginal15 M 1048576 seed (by decide)
    (source_memory (names := outputNames) (source := "vmul_6") (by decide +kernel) raw)
  exact ⟨relabel outputNames t.val, output_source.transfer_trace (model rest) limits s t.val ran.ran ran.safe,
    target_memory (names := outputNames) (target := "vto_copy_6") (by decide +kernel) words⟩

attribute [local irreducible] relabel ProjectionStep14.evaluate Kernels.original in
theorem keys (rest : Algebra Word) (s : State Word)
    (raw : MemoryAs s "vmul_5" 1835008
      (fun i => fp (FP.mul .ieeeValue (WitnessInput.keyHeads i) projectionScale))) :
    ∃ t, Trace (model rest) limits (slice 94 5) s t ∧ keyWeightWords t := by
  let seed := relabel keyNames.symm s
  let M := projectionRest (witnessRest (literalRest rest))
  let t := ProjectionStep14.evaluate "" M 1835008 seed
  have ran : Trace (model rest) (sourceBounds keyNames limits)
      (ProjectionStep14.code "" 1835008).surfaceBody seed t.val :=
    ⟨t.property, ProjectionStep14.safe "" M 1835008 seed _
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have words := ProjectionStep14.words "" M 1835008 seed (by decide)
    (source_memory (names := keyNames) (source := "vmul_5") (by decide +kernel) raw)
  exact ⟨relabel keyNames t.val, key_source.transfer_trace (model rest) limits s t.val ran.ran ran.safe,
    target_memory (names := keyNames) (target := "vto_copy_18") (by decide +kernel) words⟩

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem layout :
    slice 70 5 ++ (slice 75 19 ++ slice 94 5) = slice 70 29 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model rest) limits (body.take 99) s t ∧ Ready t := by
  obtain ⟨a, initial, p⟩ := ReferencePrefix.execute (literalRest rest) s input
  obtain ⟨b, cast, outputWeights⟩ := output rest a p.outputWeightScaled
  obtain ⟨c, maskRun, sinkWords, maskWords⟩ := ReferenceSink.execute rest b
    (keep cast (by decide +kernel) (keep initial (by decide +kernel) sink))
  obtain ⟨t, keysRun, keyWords⟩ := keys rest c (keep (cast.concat maskRun) (by decide +kernel) p.keyHeadsScaled)
  have tail : Trace (model rest) limits (slice 70 29) a t :=
    layout ▸ cast.concat (maskRun.concat keysRun)
  exact ⟨t, concatenate_prefix (body := body) initial tail,
    ⟨⟨keep tail (by decide +kernel) p.tokens, keep tail (by decide +kernel) p.queryWeight,
        keep tail (by decide +kernel) p.queryGain, keep tail (by decide +kernel) p.queryHeads,
        keep tail (by decide +kernel) p.keyWeight, keep tail (by decide +kernel) p.keyGain,
        keep tail (by decide +kernel) p.keyHeadsScaled, keep tail (by decide +kernel) p.outputWeightScaled⟩,
      keyWords, keep (maskRun.concat keysRun) (by decide +kernel) outputWeights,
      keep keysRun (by decide +kernel) sinkWords, keep keysRun (by decide +kernel) maskWords⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation
