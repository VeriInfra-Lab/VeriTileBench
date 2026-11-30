import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferencePrefixSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferencePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest oldCausalWord)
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
set_option maxRecDepth 20000
set_option maxHeartbeats 2700000
attribute [local irreducible] Transfers

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev donorBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev donorBounds := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev oldSlice (offset count : Nat) := (donorBody.drop offset).take count
private abbrev configure (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)

private def maskNames : Renaming :=
  Renaming.registerOnly (((Equiv.swap "r18_z" "r15_z").trans (Equiv.swap "r18_value" "r15_value")).trans
    ((Equiv.swap "r19_z" "r16_z").trans (Equiv.swap "r19_value" "r16_value")))

private theorem mask_source :
    ProgramCorrespondence maskNames
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 90).take 9) (slice 75 9) := by
  prove_register_correspondence

private def outPorts : List RegionName := ["vmul_6", "vto_copy_6"]

private theorem out_capacity (r : RegionName) (found : r ∈ outPorts) : donorBounds r = limits r := by
  have checked : outPorts.all (fun x => decide (donorBounds x = limits x)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r found)

private theorem weights_source : oldSlice 70 5 = slice 70 5 := rfl

private theorem weights_bounds (M : Algebra Word) : Transfers M donorBounds limits (oldSlice 70 5) := by
  prove_bound_transfer out_capacity

private theorem key_source :
    ProgramCorrespondence ReferenceAttentionSource.names (oldSlice 94 5) (slice 84 5) := by
  prove_reduction_correspondence

private theorem key_bounds (M : Algebra Word) :
    Transfers M donorBounds (sourceBounds ReferenceAttentionSource.names limits) (oldSlice 94 5) := by
  prove_bound_transfer ReferenceAttentionSource.capacity

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (unchanged : code.all (avoids r) = Bool.true)
    (before : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i fit => (preserved M r i code unchanged s t ran.ran).trans (before i fit)

private theorem partition :
    slice 70 5 ++ (slice 75 9 ++ slice 84 5) = slice 70 19 := rfl

structure Ready (s : State Word) : Prop where
  prepared : Prepared s
  keys : MemoryAs s "vto_copy_16" 1835008
    (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  output : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)
  mask : MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))

attribute [local irreducible] relabel Kernels.original in
private theorem read_mask (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice 75 9) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨t, ran, word, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.MaskReuse.execute_mask
    (witnessRest (projectionRest (literalRest (configure rest)))) (sourceBounds maskNames limits)
    (relabel maskNames.symm s) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel maskNames t, mask_source.transfer_trace (arithmetic rest) limits s t ran.ran ran.safe,
    target_memory (names := maskNames) (target := "vmasked_fill") (by decide +kernel) word⟩

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (sourceInput : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (body.take 89) s t ∧ Ready t := by
  let M := arithmetic rest
  obtain ⟨a, sourcePrefix, prepared⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix.execute
    (literalRest (configure rest)) s sourceInput
  have first : Trace M limits (body.take 70) s a := ReferencePrefixSource.execute M s a sourcePrefix
  obtain ⟨b, sourceWeights, outputWeights⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.output
    (configure rest) a prepared.outputWeightScaled
  have weights : Trace M limits (slice 70 5) a b :=
    pin ⟨sourceWeights.ran, trace M donorBounds limits _ (weights_bounds M) a sourceWeights.safe⟩ weights_source
  obtain ⟨c, maskRun, maskWords⟩ := read_mask rest b
  let rename := ReferenceAttentionSource.names
  obtain ⟨d, sourceKeys, keyWords⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.keys
    (configure rest) (relabel rename.symm c)
    (source_memory (names := rename) (source := "vmul_5") (by decide +kernel)
      (keep (weights.concat maskRun) (by decide +kernel) prepared.keyHeadsScaled))
  let t := relabel rename d
  have keys : Trace M limits (slice 84 5) c t :=
    ReferenceAttentionSource.transfer M _ _ c d key_source (key_bounds M) sourceKeys
  have tail := pin (weights.concat (maskRun.concat keys)) partition
  exact ⟨t, concatenate_prefix (body := body) first tail,
    ⟨⟨keep tail (by decide +kernel) prepared.tokens, keep tail (by decide +kernel) prepared.queryWeight,
        keep tail (by decide +kernel) prepared.queryGain, keep tail (by decide +kernel) prepared.queryHeads,
        keep tail (by decide +kernel) prepared.keyWeight, keep tail (by decide +kernel) prepared.keyGain,
        keep tail (by decide +kernel) prepared.keyHeadsScaled, keep tail (by decide +kernel) prepared.outputWeightScaled⟩,
      target_memory (names := rename) (target := "vto_copy_16") (by decide +kernel) keyWords,
      keep (maskRun.concat keys) (by decide +kernel) outputWeights, keep keys (by decide +kernel) maskWords⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferencePreparation
