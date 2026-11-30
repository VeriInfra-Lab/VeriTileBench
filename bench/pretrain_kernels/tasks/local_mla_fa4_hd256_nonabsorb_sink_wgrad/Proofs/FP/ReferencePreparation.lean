import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceSink

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferencePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceFrontSource (targetBody limits slice names)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

private abbrev OldReady := local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferencePrefix.Prepared

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (known i hi)

private theorem materialize {s : State Word} {old actual : RegionName} {n : Nat} {words : Nat → Cell Word}
    (binding : names.regions old = actual) (known : MemoryAs (relabel names.symm s) old n words) :
    MemoryAs s actual n words :=
  relabel_inverse names s ▸ target_memory (names := names) binding known

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids (names.regions r)) = Bool.true)
    (known : MemoryAs (relabel names.symm s) r n words) : MemoryAs (relabel names.symm t) r n words :=
  source_memory (names := names) rfl (keep ran frame (materialize rfl known))

private theorem after_output : slice targetBody 75 19 ++ slice targetBody 94 5 =
    slice targetBody 75 24 := rfl

private theorem after_initial : slice targetBody 70 5 ++ slice targetBody 75 24 =
    slice targetBody 70 29 := rfl

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 99) s t ∧ OldReady (relabel names.symm t) ∧
      MemoryAs (relabel names.symm t) "vto_copy_18" 8 (fun _ => bf negativeInf16) ∧
      MemoryAs (relabel names.symm t) "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨a, initial, observed⟩ := ReferenceInitial.execute rest s input
  obtain ⟨b, output, weights⟩ := ProjectionCasts.original_output rest a
    (materialize (old := "vmul_6") (by decide +kernel) observed.preOutput)
  have beforeSink := concatenate_prefix (body := targetBody) (offset := 70) (count := 5) initial output
  obtain ⟨c, sink, savedSink, mask⟩ := ReferenceSink.execute rest b
    (keep beforeSink (by decide +kernel) input.sinkLogits)
  obtain ⟨t, narrowed, key⟩ := ProjectionCasts.original_key rest c
    (keep (output.concat sink) (by decide +kernel)
      (materialize (old := "vmul_5") (by decide +kernel) observed.preKey))
  have tail := pin (sink.concat narrowed) after_output
  have after := pin (output.concat tail) after_initial
  have ready : OldReady (relabel names.symm t) :=
    ⟨retain after (by decide +kernel) observed.values,
      retain after (by decide +kernel) observed.queryWeight,
      retain after (by decide +kernel) observed.queryNorm,
      retain after (by decide +kernel) observed.queryHeads,
      retain after (by decide +kernel) observed.keyWeight,
      retain after (by decide +kernel) observed.keyNorm,
      source_memory (names := names) (target := "vto_copy_18") (by decide +kernel) key,
      source_memory (names := names) (target := "vto_copy_6") (by decide +kernel)
        (keep tail (by decide +kernel) weights)⟩
  exact ⟨t, concatenate_prefix (body := targetBody) (offset := 70) (count := 29) initial after, ready,
    source_memory (names := names) (target := "vto_copy_14") (by decide +kernel)
      (keep narrowed (by decide +kernel) savedSink),
    source_memory (names := names) (target := "vmasked_fill") (by decide +kernel)
      (keep narrowed (by decide +kernel) mask)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferencePreparation
