import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidatePackedLogits

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest newCausalHDWord)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp causalOff witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateRowWords (logit)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (cast_same)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization (causalRow causalLane probabilityCell)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev surface := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private theorem append {names : Renaming} {a b c d : List ComputeStmt}
    (left : ProgramCorrespondence names a b) (right : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction left with
  | empty => exact right
  | cons h _ ih => exact .cons h ih

def logitCell (i : Nat) : Cell Word :=
  fp (logit (causalRow i) (causalLane i))

private theorem packed_word (s : State Word) (scores sinks : RegionName) (i : Nat)
    (input : MemoryAs s scores 131072 (fun j => fp (newCausalHDWord j)))
    (sink : MemoryAs s sinks 8 (fun _ => fp negativeInfinity)) :
    Cell.mk .real (if i % 129 < 128 then
      (s.mem scores (i / 16512 % 8 * 16384 + i / 129 % 128 * 128 + i % 129 % 128)).read .real
      else (s.mem sinks (i / 16512 % 8)).read .real) = logitCell i := by
  simp only [logitCell, logit, causalLane, Fin.val_mk]
  have rowBound : i / 129 % 128 < 128 := Nat.mod_lt _ (by decide)
  have columnBound : i % 129 < 129 := Nat.mod_lt _ (by decide)
  by_cases live : i % 129 < 128
  · rw [if_pos live, Nat.mod_eq_of_lt live, input _ (by omega), read_fp]
    unfold newCausalHDWord causalOff causalRow
    have atRow : (i / 16512 % 8 * 16384 + i / 129 % 128 * 128 + i % 129) / 128 % 128 =
        i / 129 % 128 := by omega
    have atLane : (i / 16512 % 8 * 16384 + i / 129 % 128 * 128 + i % 129) % 128 =
        i % 129 := by omega
    rw [atRow, atLane]
    simp only [Fin.val_mk]
    by_cases active : i % 129 ≤ i / 129 % 128
    · rw [decide_eq_false (by omega), if_pos active] <;> rfl
    · rw [decide_eq_true (by omega), if_neg active] <;> rfl
  · rw [if_neg live, sink _ (Nat.mod_lt _ (by decide)), read_fp,
      if_neg (by change ¬ i % 129 ≤ i / 129 % 128; omega)]
    rfl


private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {region : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : run M code s = some t) (frame : code.all (avoids region) = Bool.true)
    (word : MemoryAs s region n f) : MemoryAs t region n f :=
  fun i live => (preserved M region i _ frame s t ran).trans (word i live)

namespace first

private def namesForBlock : Renaming :=
  ⟨Equiv.refl _, (Equiv.swap ("candidate_vto_copy_14" : RegionName) "candidate_vto_copy_18").trans
    (Equiv.swap "candidate_vto_copy_24" "candidate_vto_copy_25")⟩

private theorem widen_source :
    ProgramCorrespondence namesForBlock (SinkWidening.candidateFirstCode 8).surfaceBody
      ((surface.drop 320).take 5) := by
  prove_register_correspondence

private theorem concat_source :
    ProgramCorrespondence namesForBlock (SinkConcatenation.candidateFirstCode 132096).surfaceBody
      ((surface.drop 325).take 5) := by
  prove_register_correspondence

private theorem before_layout :
    (surface.drop 320).take 5 ++ (surface.drop 325).take 5 = (surface.drop 320).take 10 := rfl

private theorem observed_layout :
    (surface.drop 320).take 10 ++ (surface.drop 330).take 11 = (surface.drop 320).take 21 := rfl

attribute [local irreducible] relabel SinkWidening.runCandidateFirst SinkConcatenation.runCandidateFirst in
private theorem all_words (rest : Algebra Word) (s : State Word)
    (score : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (model rest) limits ((surface.drop 320).take 21) s t ∧
      MemoryAs t "candidate_vsoftmax" 132096 probabilityCell ∧ MemoryAs t "candidate_vcat_4" 132096 logitCell := by
  let names := namesForBlock
  let input := relabel names.symm s
  let M := model rest
  let donorLimits := sourceBounds names limits
  let a := SinkWidening.runCandidateFirst rest 8 input
  let b := SinkConcatenation.runCandidateFirst M 132096 a.val
  have widen : Trace M donorLimits (SinkWidening.candidateFirstCode 8).surfaceBody input a.val :=
    ⟨a.property, SinkWidening.safeCandidateFirst rest 8 input donorLimits
      (by decide) (by decide +kernel) (by decide +kernel)⟩
  have pack : Trace M donorLimits (SinkConcatenation.candidateFirstCode 132096).surfaceBody a.val b.val :=
    ⟨b.property, SinkConcatenation.safeCandidateFirst M 132096 a.val donorLimits
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have scores : MemoryAs a.val "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) := by
    intro i live
    exact (SinkWidening.frameCandidateFirst rest 8 input "candidate_vmasked_fill_2" i (Or.inl (by decide))).trans
      (source_memory (names := names) (source := "candidate_vmasked_fill_2") (by decide +kernel) score i live)
  have sinkWords := SinkLogits.first_sink rest input (source_memory (names := names) (source := "candidate_vto_copy_14") (by decide +kernel) sink)
  have joined : MemoryAs b.val "candidate_vcat_4" 132096 logitCell := by
    intro i live
    have observed := SinkConcatenation.candidateFirst_at M 132096 a.val i live (fun p w => cast_same _ p .real w)
      (fun _ => rfl)
    exact observed.trans (packed_word a.val "candidate_vmasked_fill_2" "candidate_vto_copy_24" i scores sinkWords)
  have source : ProgramCorrespondence names
      ((SinkWidening.candidateFirstCode 8).surfaceBody ++
        (SinkConcatenation.candidateFirstCode 132096).surfaceBody)
      ((surface.drop 320).take 10) :=
    before_layout ▸ append widen_source concat_source
  have start := widen.concat pack
  have tracedPrefix : Trace M limits ((surface.drop 320).take 10) s (relabel names b.val) :=
    source.transfer_trace M limits s b.val start.ran start.safe
  have packed : MemoryAs (relabel names b.val) "candidate_vcat_4" 132096 logitCell :=
    target_memory (names := names) (target := "candidate_vcat_4") (by decide +kernel) joined
  obtain ⟨t, complete, probability⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateNormalization.first.execute rest s score sink
  have whole : run M (((surface.drop 320).take 10) ++ ((surface.drop 330).take 11)) s = some t :=
    observed_layout.symm ▸ complete.ran
  have tail : run M ((surface.drop 330).take 11) (relabel names b.val) = some t := by
    rw [run_append, tracedPrefix.ran] at whole
    exact whole
  exact ⟨t, complete, probability, keep tail (by decide +kernel) packed⟩


#axiomsClean all_words
end first

namespace second

private def namesForBlock : Renaming :=
  ⟨(List.formPerm (["r78_z", "r76_z", "r74_z"] : List RegName))
      |>.trans (List.formPerm (["r78_value", "r76_value", "r74_value"] : List RegName))
      |>.trans (Equiv.swap "r78_lane" "r76_lane")
      |>.trans (Equiv.swap "r78_row_values" "r76_row_values")
      |>.trans (Equiv.swap "r78_maximum" "r76_maximum")
      |>.trans (Equiv.swap "r78_weights" "r76_weights")
      |>.trans (Equiv.swap "r78_total" "r76_total")
      |>.trans (Equiv.swap "r77_z" "r75_z")
      |>.trans (Equiv.swap "r77_value" "r75_value"),
    (Equiv.swap ("candidate_vto_copy_14" : RegionName) "candidate_vto_copy_18").trans
      (Equiv.swap "candidate_vto_copy_28" "candidate_vto_copy_29")⟩

private theorem widen_source :
    ProgramCorrespondence namesForBlock (SinkWidening.candidateSecondCode 8).surfaceBody
      ((surface.drop 377).take 5) := by
  prove_register_correspondence

private theorem concat_source :
    ProgramCorrespondence namesForBlock (SinkConcatenation.candidateSecondCode 132096).surfaceBody
      ((surface.drop 382).take 5) := by
  prove_register_correspondence

private theorem before_layout :
    (surface.drop 377).take 5 ++ (surface.drop 382).take 5 = (surface.drop 377).take 10 := rfl

private theorem observed_layout :
    (surface.drop 377).take 10 ++ (surface.drop 387).take 11 = (surface.drop 377).take 21 := rfl

attribute [local irreducible] relabel SinkWidening.runCandidateSecond SinkConcatenation.runCandidateSecond in
private theorem all_words (rest : Algebra Word) (s : State Word)
    (score : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (model rest) limits ((surface.drop 377).take 21) s t ∧
      MemoryAs t "candidate_vsoftmax_1" 132096 probabilityCell ∧ MemoryAs t "candidate_vcat_5" 132096 logitCell := by
  let names := namesForBlock
  let input := relabel names.symm s
  let M := model rest
  let donorLimits := sourceBounds names limits
  let a := SinkWidening.runCandidateSecond rest 8 input
  let b := SinkConcatenation.runCandidateSecond M 132096 a.val
  have widen : Trace M donorLimits (SinkWidening.candidateSecondCode 8).surfaceBody input a.val :=
    ⟨a.property, SinkWidening.safeCandidateSecond rest 8 input donorLimits
      (by decide) (by decide +kernel) (by decide +kernel)⟩
  have pack : Trace M donorLimits (SinkConcatenation.candidateSecondCode 132096).surfaceBody a.val b.val :=
    ⟨b.property, SinkConcatenation.safeCandidateSecond M 132096 a.val donorLimits
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have scores : MemoryAs a.val "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)) := by
    intro i live
    exact (SinkWidening.frameCandidateSecond rest 8 input "candidate_vmasked_fill_3" i (Or.inl (by decide))).trans
      (source_memory (names := names) (source := "candidate_vmasked_fill_3") (by decide +kernel) score i live)
  have sinkWords := SinkLogits.second_sink rest input (source_memory (names := names) (source := "candidate_vto_copy_14") (by decide +kernel) sink)
  have joined : MemoryAs b.val "candidate_vcat_5" 132096 logitCell := by
    intro i live
    have observed := SinkConcatenation.candidateSecond_at M 132096 a.val i live (fun p w => cast_same _ p .real w)
      (fun _ => rfl)
    exact observed.trans (packed_word a.val "candidate_vmasked_fill_3" "candidate_vto_copy_28" i scores sinkWords)
  have source : ProgramCorrespondence names
      ((SinkWidening.candidateSecondCode 8).surfaceBody ++
        (SinkConcatenation.candidateSecondCode 132096).surfaceBody)
      ((surface.drop 377).take 10) :=
    before_layout ▸ append widen_source concat_source
  have start := widen.concat pack
  have tracedPrefix : Trace M limits ((surface.drop 377).take 10) s (relabel names b.val) :=
    source.transfer_trace M limits s b.val start.ran start.safe
  have packed : MemoryAs (relabel names b.val) "candidate_vcat_5" 132096 logitCell :=
    target_memory (names := names) (target := "candidate_vcat_5") (by decide +kernel) joined
  obtain ⟨t, complete, probability⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateNormalization.second.execute rest s score sink
  have whole : run M (((surface.drop 377).take 10) ++ ((surface.drop 387).take 11)) s = some t :=
    observed_layout.symm ▸ complete.ran
  have tail : run M ((surface.drop 387).take 11) (relabel names b.val) = some t := by
    rw [run_append, tracedPrefix.ran] at whole
    exact whole
  exact ⟨t, complete, probability, keep tail (by decide +kernel) packed⟩


#axiomsClean all_words
end second

attribute [local irreducible] relabel Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_4" 131072 (fun i => fp (newCausalHDWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (model rest) WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop 328).take 21) s t ∧
      MemoryAs t "candidate_vsoftmax_2" 132096 probabilityCell ∧ MemoryAs t "candidate_vcat_7" 132096 logitCell := by
  let names := CandidateScoreSource.NormalizeFirst.names
  let seed := relabel names.symm s
  have inputs : MemoryAs seed "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) :=
    source_memory (names := names) (source := "candidate_vmasked_fill_2") (by decide +kernel) scores
  have raw : MemoryAs seed "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) :=
    source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) sink
  obtain ⟨t, ran, words, logits⟩ := first.all_words rest seed inputs raw
  exact ⟨relabel names t, CandidateScoreSource.NormalizeFirst.transport (model rest) s t ran,
    target_memory (names := names) (target := "candidate_vsoftmax_2") (by decide +kernel) words,
    target_memory (names := names) (target := "candidate_vcat_7") (by decide +kernel) logits⟩

#axiomsClean first

attribute [local irreducible] relabel Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "candidate_vmasked_fill_5" 131072 (fun i => fp (newCausalHDWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (model rest) WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop 405).take 21) s t ∧
      MemoryAs t "candidate_vsoftmax_3" 132096 probabilityCell ∧ MemoryAs t "candidate_vcat_8" 132096 logitCell := by
  let names := CandidateScoreSource.NormalizeSecond.names
  let seed := relabel names.symm s
  have inputs : MemoryAs seed "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)) :=
    source_memory (names := names) (source := "candidate_vmasked_fill_3") (by decide +kernel) scores
  have raw : MemoryAs seed "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) :=
    source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) sink
  obtain ⟨t, ran, words, logits⟩ := second.all_words rest seed inputs raw
  exact ⟨relabel names t, CandidateScoreSource.NormalizeSecond.transport (model rest) s t ran,
    target_memory (names := names) (target := "candidate_vsoftmax_3") (by decide +kernel) words,
    target_memory (names := names) (target := "candidate_vcat_8") (by decide +kernel) logits⟩

#axiomsClean second


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidatePackedLogits
