import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.OutputWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.Sink

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest candidate_trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input Prepared)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidatePreparationSource (slice limits former names donorBody targetBody)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (known i hi)

private theorem materialize {s : State Word} {old actual : RegionName} {n : Nat} {words : Nat → Cell Word}
    (binding : names.regions old = actual) (known : MemoryAs (relabel names.symm s) old n words) :
    MemoryAs s actual n words :=
  relabel_inverse names s ▸ target_memory (names := names) binding known

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids (names.regions r)) = Bool.true)
    (known : MemoryAs (relabel names.symm s) r n f) : MemoryAs (relabel names.symm t) r n f :=
  source_memory (names := names) rfl (keep ran frame (materialize rfl known))

private theorem output_cast (rest : Algebra Word) (s : State Word)
    (weight : MemoryAs (relabel names.symm s) "candidate_vmul_6" 1048576 (fun _ => fp zero32)) :
    ∃ t, Trace (model rest) limits (slice targetBody 70 5) s t ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun _ => bf plus16) := by
  let cfg := witnessRest (literalRest rest)
  let seed := relabel names.symm s
  let t := runCandidate15 cfg 1048576 seed
  have runs : Trace (model rest) former (widthCandidate15 1048576).surfaceBody seed t.val :=
    ⟨t.property, safeCandidate15 cfg 1048576 seed former (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have seen := stageWordsCandidate15 cfg 1048576 seed (Nat.le_refl _) weight
  exact ⟨relabel names t.val, CandidatePreparationSource.OutputWeights.transport (model rest) s t.val (pin runs rfl),
    target_memory (names := names) (source := "candidate_vto_copy_6") (by decide +kernel) seen⟩

private theorem sink_cast (rest : Algebra Word) (s : State Word)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model rest) limits (slice targetBody 75 10) s t ∧
      MemoryAs t "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, word, _⟩ := candidate_trace rest former seed
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (source_memory (names := names) (source := "parameter7") (by decide +kernel) sink)
  exact ⟨relabel names t, CandidatePreparationSource.Sink.transport (model rest) s t ran,
    target_memory (names := names) (source := "candidate_vto_copy_14") (by decide +kernel) word⟩

private theorem after_weight : slice targetBody 75 10 ++ slice targetBody 85 5 =
    slice targetBody 75 15 := rfl

private theorem after_initial : slice targetBody 70 5 ++ slice targetBody 75 15 =
    slice targetBody 70 20 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (model rest) limits (targetBody.take 90) s t ∧ Prepared "candidate_" (relabel names.symm t) := by
  obtain ⟨a, pre, before⟩ := CandidateInitial.execute rest s input
  obtain ⟨b, output, weights⟩ := output_cast rest a before.preOutput
  have beforeSink := concatenate_prefix (body := targetBody) (offset := 70) (count := 5) pre output
  obtain ⟨c, sink, sinkWord⟩ := sink_cast rest b (keep beforeSink (by decide +kernel) input.sinkLogits)
  obtain ⟨t, key, keyWord⟩ := ProjectionCasts.candidate_key rest c
    (keep (output.concat sink) (by decide +kernel)
      (materialize (old := "candidate_vmul_5") (by decide +kernel) before.preKey))
  have narrowed := pin (sink.concat key) after_weight
  have tail := pin (output.concat narrowed) after_initial
  exact ⟨t, concatenate_prefix (body := targetBody) (offset := 70) (count := 20) pre tail,
    ⟨retain tail (by decide +kernel) before.values,
      retain tail (by decide +kernel) before.queryWeight,
      retain tail (by decide +kernel) before.queryNorm,
      retain tail (by decide +kernel) before.queryHeads,
      retain tail (by decide +kernel) before.keyWeight,
      retain tail (by decide +kernel) before.keyNorm,
      source_memory (names := names) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_18")
        (by decide +kernel) keyWord,
      source_memory (names := names) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6")
        (by decide +kernel) (keep narrowed (by decide +kernel) weights),
      source_memory (names := names) (source := "candidate_vto_copy_14") (target := "candidate_vto_copy_14")
        (by decide +kernel) (keep key (by decide +kernel) sinkWord)⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePreparation
