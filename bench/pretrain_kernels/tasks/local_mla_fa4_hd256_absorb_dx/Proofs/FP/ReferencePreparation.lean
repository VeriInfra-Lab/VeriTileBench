import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferencePrefixSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferencePreparation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferencePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest oldCausalWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs Prepared)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 4000000
attribute [local irreducible] Transfers

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev donorBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev donorBounds := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev oldSlice (offset count : Nat) := (donorBody.drop offset).take count
private abbrev configure (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)

private def keyNames : Renaming :=
  ⟨(Equiv.swap ("r19_z" : RegName) "r14_z").trans (Equiv.swap "r19_value" "r14_value"),
    Equiv.swap ("vto_copy_18" : RegionName) "vto_copy_5"⟩

private def outputNames : Renaming :=
  Renaming.registerOnly ((Equiv.swap ("r14_z" : RegName) "r15_z").trans (Equiv.swap "r14_value" "r15_value"))

private def maskNames : Renaming :=
  Renaming.registerOnly (((Equiv.swap ("r18_z" : RegName) "r16_z").trans (Equiv.swap "r18_value" "r16_value")).trans
    ((Equiv.swap "r19_z" "r17_z").trans (Equiv.swap "r19_value" "r17_value")))

private theorem key_source : ProgramCorrespondence keyNames (oldSlice 94 5) (slice 70 5) := by
  prove_reduction_correspondence

private theorem output_source : ProgramCorrespondence outputNames (oldSlice 70 5) (slice 75 5) := by
  prove_reduction_correspondence

private theorem mask_source :
    ProgramCorrespondence maskNames
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 90).take 9) (slice 80 9) := by
  prove_register_correspondence

private theorem capacity (rename : Renaming) (ports : List RegionName)
    (checked : ports.all (fun r => decide (donorBounds r = sourceBounds rename limits r)) = Bool.true)
    (r : RegionName) (present : r ∈ ports) :
    donorBounds r = sourceBounds rename limits r :=
  of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem key_capacity (r : RegionName) (seen : r ∈ (["vmul_5", "vto_copy_18"] : List RegionName)) :
    donorBounds r = sourceBounds keyNames limits r :=
  capacity keyNames _ (by decide +kernel) r seen

private theorem output_capacity (r : RegionName) (seen : r ∈ (["vmul_6", "vto_copy_6"] : List RegionName)) :
    donorBounds r = sourceBounds outputNames limits r :=
  capacity outputNames _ (by decide +kernel) r seen

private theorem key_bounds (M : Algebra Word) :
    Transfers M donorBounds (sourceBounds keyNames limits) (oldSlice 94 5) := by
  prove_bound_transfer key_capacity

private theorem output_bounds (M : Algebra Word) :
    Transfers M donorBounds (sourceBounds outputNames limits) (oldSlice 70 5) := by
  prove_bound_transfer output_capacity

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M limits code s t) (unchanged : code.all (avoids r) = Bool.true)
    (before : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i fit => (preserved M r i code unchanged s t ran.ran).trans (before i fit)

private theorem layout :
    slice 70 5 ++ (slice 75 5 ++ slice 80 9) = slice 70 19 := rfl

structure Ready (s : State Word) : Prop where
  prepared : Prepared s
  keys : MemoryAs s "vto_copy_5" 1835008
    (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  output : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))

attribute [local irreducible] relabel Kernels.original in
private theorem read_mask (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice 80 9) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨t, ran, words, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.MaskReuse.execute_mask
    (witnessRest (projectionRest (literalRest (configure rest)))) (sourceBounds maskNames limits)
    (relabel maskNames.symm s) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel maskNames t, mask_source.transfer_trace (arithmetic rest) limits s t ran.ran ran.safe,
    target_memory (names := maskNames) (target := "vmasked_fill") (by decide +kernel) words⟩

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (sourceInput : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (body.take 89) s t ∧ Ready t := by
  let M := arithmetic rest
  obtain ⟨a, sourcePrefix, p⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix.execute
    (literalRest (configure rest)) s sourceInput
  have first : Trace M limits (body.take 70) s a := ReferencePrefixSource.execute M s a sourcePrefix
  obtain ⟨b, oldKeys, keyWords⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.keys
    (configure rest) (relabel keyNames.symm a)
    (source_memory (names := keyNames) (source := "vmul_5") (by decide +kernel) p.keyHeadsScaled)
  let afterKeys := relabel keyNames b
  have keys : Trace M limits (slice 70 5) a afterKeys :=
    key_source.transfer_trace M limits a b oldKeys.ran
      (trace M donorBounds (sourceBounds keyNames limits) _ (key_bounds M) _ oldKeys.safe)
  obtain ⟨c, oldOutput, outputWords⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.output
    (configure rest) (relabel outputNames.symm afterKeys)
    (source_memory (names := outputNames) (source := "vmul_6") (by decide +kernel)
      (keep keys (by decide +kernel) p.outputWeightScaled))
  let afterOutput := relabel outputNames c
  have output : Trace M limits (slice 75 5) afterKeys afterOutput :=
    output_source.transfer_trace M limits afterKeys c oldOutput.ran
      (trace M donorBounds (sourceBounds outputNames limits) _ (output_bounds M) _ oldOutput.safe)
  obtain ⟨t, mask, maskWords⟩ := read_mask rest afterOutput
  have tail := pin (keys.concat (output.concat mask)) layout
  exact ⟨t, concatenate_prefix (body := body) first tail,
    ⟨⟨keep tail (by decide +kernel) p.tokens, keep tail (by decide +kernel) p.queryWeight,
        keep tail (by decide +kernel) p.queryGain, keep tail (by decide +kernel) p.queryHeads,
        keep tail (by decide +kernel) p.keyWeight, keep tail (by decide +kernel) p.keyGain,
        keep tail (by decide +kernel) p.keyHeadsScaled, keep tail (by decide +kernel) p.outputWeightScaled⟩,
      keep (output.concat mask) (by decide +kernel)
        (target_memory (names := keyNames) (source := "vto_copy_18") (by decide +kernel) keyWords),
      keep mask (by decide +kernel)
        (target_memory (names := outputNames) (source := "vto_copy_6") (by decide +kernel) outputWords),
      maskWords⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferencePreparation
