import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateFirstNormalizeSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateSecondNormalizeSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateNormalizeScores
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp newCausalWord witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (score_at)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (cast_same)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17500000

private abbrev surface := SourceLayout.candidate
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev donorBody :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev donorLimits := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev donorBackend :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model
private abbrev model := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SinkPreparation.backend
private abbrev literalRest :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest

def causalRow (i : Nat) : Fin 128 := ⟨i / 129 % 128, Nat.mod_lt _ (by decide)⟩

def causalLane (i : Nat) : Fin 129 := ⟨i % 129, Nat.mod_lt _ (by decide)⟩

def logitCell (i : Nat) := fp (CandidateRowWords.logit (causalRow i) (causalLane i))

def probabilityCell (i : Nat) := fp (CandidateRowWords.probability (causalRow i) (causalLane i))

private theorem packed_word (s : State Word) (scores sinks : RegionName) (i : Nat)
    (input : MemoryAs s scores 131072 (fun j => fp (newCausalWord j)))
    (sink : MemoryAs s sinks 8 (fun _ => fp negativeInfinity)) :
    Cell.mk .real (if i % 129 < 128 then
      (s.mem scores (i / 16512 % 8 * 16384 + i / 129 % 128 * 128 + i % 129 % 128)).read .real
      else (s.mem sinks (i / 16512 % 8)).read .real) = logitCell i := by
  simp only [logitCell, CandidateRowWords.logit, causalLane, Fin.val_mk]
  by_cases live : i % 129 < 128
  · let group : Fin 8 := ⟨i / 16512 % 8, Nat.mod_lt _ (by decide)⟩
    let lane : Fin 128 := ⟨i % 129, live⟩
    have check := score_at group (causalRow i) lane
    change newCausalWord (i / 16512 % 8 * 16384 + i / 129 % 128 * 128 + i % 129) = _ at check
    rw [if_pos live, dif_pos live, Nat.mod_eq_of_lt live, input _ (by omega), read_fp, check]
    rfl
  · rw [if_neg live, dif_neg live, sink _ (Nat.mod_lt _ (by decide)), read_fp]
    rfl

private theorem row_address (i : Nat) (j : Fin 129) :
    causalRow (i / 16512 % 8 * 16512 + i / 129 % 128 * 129 + j.val % 129) = causalRow i := by
  dsimp [causalRow]
  apply Fin.ext
  dsimp only
  have bound := j.isLt
  omega

private theorem lane_address (i : Nat) (j : Fin 129) :
    causalLane (i / 16512 % 8 * 16512 + i / 129 % 128 * 129 + j.val % 129) = j := by
  apply Fin.ext
  dsimp [causalLane]
  have bound := j.isLt
  omega

private theorem row_reads (s : State Word) (name : RegionName) (i : Nat) (j : Fin 129)
    (words : MemoryAs s name 132096 logitCell) :
    (s.mem name (i / 16512 % 8 * 16512 + i / 129 % 128 * 129 + j.val % 129)).read .real =
      store32 (CandidateRowWords.logit (causalRow i) j) := by
  have bound := j.isLt
  rw [words _ (by omega), logitCell, read_fp, row_address, lane_address]

#axiomsClean packed_word
#axiomsClean row_reads

namespace first

private theorem source :
    (SinkWidening.candidateFirstCode 8).surfaceBody ++
      ((SinkConcatenation.candidateFirstCode 132096).surfaceBody ++
        (SinkSoftmaxStages.candidateFirstCode 132096).surfaceBody) =
      (donorBody.drop 320).take 21 := by
  rw [SinkTailSource.candidate_first_sink, SinkTailSource.candidate_first_concat,
    SinkTailSource.candidate_first_softmax]
  rfl

attribute [local irreducible] SinkSoftmaxStages.runCandidateFirst in
private theorem readback (rest : Algebra Word) (s : State Word)
    (logits : MemoryAs s "candidate_vcat_4" 132096 logitCell) :
    MemoryAs (SinkSoftmaxStages.runCandidateFirst rest 132096 s).val "candidate_vsoftmax" 132096 probabilityCell := by
  intro i live
  let j : Fin 132096 := ⟨i, live⟩
  have read (lane : Fin 129) :
      SinkSoftmaxStages.candidateFirstRow 132096 s (j, lane, PUnit.unit) =
        store32 (CandidateRowWords.logit (causalRow i) lane) :=
    row_reads s "candidate_vcat_4" i lane logits
  have candidates := CandidateRowWords.normalized (projectionRest (literalRest rest))
    (SinkSoftmaxStages.candidateFirstRow 132096 s) j (causalRow i) (causalLane i) read
  have observed := SinkSoftmaxStages.candidateFirst_at rest 132096 s j
  change (SinkSoftmaxStages.runCandidateFirst rest 132096 s).val.mem "candidate_vsoftmax" j.val = _
  rw [observed, show
    (s.mem "candidate_vcat_4" (SinkSoftmaxStages.candidateFirstAddress j.val (j.val % 129))).read .real =
      store32 (CandidateRowWords.logit (causalRow i) (causalLane i)) from read (causalLane i)]
  exact congrArg (Cell.mk .real) candidates

attribute [local irreducible] relabel SinkWidening.runCandidateFirst
  SinkConcatenation.runCandidateFirst SinkSoftmaxStages.runCandidateFirst in
theorem execute (rest : Algebra Word) (s : State Word)
    (score : MemoryAs s "candidate_vmasked_fill_4" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (model rest) limits ((surface.drop 328).take 21) s t ∧
      MemoryAs t "candidate_vcat_7" 132096 logitCell ∧
      MemoryAs t "candidate_vsoftmax_2" 132096 probabilityCell := by
  let names := CandidateFirstNormalizeSource.names
  let input := relabel names.symm s
  let configured := withKeyWidth (withBf16Sums rest)
  let M := donorBackend configured
  let a := SinkWidening.runCandidateFirst configured 8 input
  let b := SinkConcatenation.runCandidateFirst M 132096 a.val
  let t := SinkSoftmaxStages.runCandidateFirst configured 132096 b.val
  have widen : Trace M donorLimits (SinkWidening.candidateFirstCode 8).surfaceBody input a.val :=
    ⟨a.property, SinkWidening.safeCandidateFirst configured 8 input donorLimits
      (by decide) (by decide +kernel) (by decide +kernel)⟩
  have pack : Trace M donorLimits (SinkConcatenation.candidateFirstCode 132096).surfaceBody a.val b.val :=
    ⟨b.property, SinkConcatenation.safeCandidateFirst M 132096 a.val donorLimits
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have normalize : Trace M donorLimits (SinkSoftmaxStages.candidateFirstCode 132096).surfaceBody b.val t.val :=
    ⟨t.property, SinkSoftmaxStages.safeCandidateFirst configured 132096 b.val donorLimits
      (by decide +kernel) (by decide +kernel)⟩
  have scores : MemoryAs a.val "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) := by
    intro i live
    exact (SinkWidening.frameCandidateFirst configured 8 input "candidate_vmasked_fill_2" i (Or.inl (by decide))).trans
      (source_memory (names := names) (by decide +kernel) score i live)
  have sinkWords := SinkLogits.first_sink configured input (source_memory (names := names) (by decide +kernel) sink)
  have joined : MemoryAs b.val "candidate_vcat_4" 132096 logitCell := by
    intro i live
    have observed := SinkConcatenation.candidateFirst_at M 132096 a.val i live (fun p w => cast_same _ p .real w)
      (fun _ => rfl)
    exact observed.trans (packed_word a.val "candidate_vmasked_fill_2" "candidate_vto_copy_24" i scores sinkWords)
  have kept : MemoryAs t.val "candidate_vcat_4" 132096 logitCell := fun i live =>
    (SinkSoftmaxStages.frameCandidateFirst configured 132096 b.val "candidate_vcat_4" i (Or.inl (by decide))).trans
      (joined i live)
  have ran := pin (widen.concat (pack.concat normalize)) source
  have agrees : M = model rest :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.sink_model (withBf16Sums rest)
  have transported : Trace (model rest) donorLimits ((donorBody.drop 320).take 21) input t.val :=
    Eq.mp (congrArg (fun backend => Trace backend donorLimits ((donorBody.drop 320).take 21) input t.val)
      agrees) ran
  exact ⟨relabel names t.val, CandidateFirstNormalizeSource.transport (model rest) s t.val transported,
    target_memory (names := names) (by decide +kernel) kept,
    target_memory (names := names) (by decide +kernel) (readback configured b.val joined)⟩

#axiomsClean source
#axiomsClean readback
#axiomsClean execute

end first

namespace second

private theorem source :
    (SinkWidening.candidateSecondCode 8).surfaceBody ++
      ((SinkConcatenation.candidateSecondCode 132096).surfaceBody ++
        (SinkSoftmaxStages.candidateSecondCode 132096).surfaceBody) =
      (donorBody.drop 386).take 21 := by
  rw [SinkTailSource.candidate_second_sink, SinkTailSource.candidate_second_concat,
    SinkTailSource.candidate_second_softmax]
  rfl

attribute [local irreducible] SinkSoftmaxStages.runCandidateSecond in
private theorem readback (rest : Algebra Word) (s : State Word)
    (logits : MemoryAs s "candidate_vcat_5" 132096 logitCell) :
    MemoryAs (SinkSoftmaxStages.runCandidateSecond rest 132096 s).val "candidate_vsoftmax_1" 132096 probabilityCell := by
  intro i live
  let j : Fin 132096 := ⟨i, live⟩
  have read (lane : Fin 129) :
      SinkSoftmaxStages.candidateSecondRow 132096 s (j, lane, PUnit.unit) =
        store32 (CandidateRowWords.logit (causalRow i) lane) :=
    row_reads s "candidate_vcat_5" i lane logits
  have candidates := CandidateRowWords.normalized (projectionRest (literalRest rest))
    (SinkSoftmaxStages.candidateSecondRow 132096 s) j (causalRow i) (causalLane i) read
  have observed := SinkSoftmaxStages.candidateSecond_at rest 132096 s j
  change (SinkSoftmaxStages.runCandidateSecond rest 132096 s).val.mem "candidate_vsoftmax_1" j.val = _
  rw [observed, show
    (s.mem "candidate_vcat_5" (SinkSoftmaxStages.candidateSecondAddress j.val (j.val % 129))).read .real =
      store32 (CandidateRowWords.logit (causalRow i) (causalLane i)) from read (causalLane i)]
  exact congrArg (Cell.mk .real) candidates

attribute [local irreducible] relabel SinkWidening.runCandidateSecond
  SinkConcatenation.runCandidateSecond SinkSoftmaxStages.runCandidateSecond in
theorem execute (rest : Algebra Word) (s : State Word)
    (score : MemoryAs s "candidate_vmasked_fill_5" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (model rest) limits ((surface.drop 405).take 21) s t ∧
      MemoryAs t "candidate_vcat_8" 132096 logitCell ∧
      MemoryAs t "candidate_vsoftmax_3" 132096 probabilityCell := by
  let names := CandidateSecondNormalizeSource.names
  let input := relabel names.symm s
  let configured := withKeyWidth (withBf16Sums rest)
  let M := donorBackend configured
  let a := SinkWidening.runCandidateSecond configured 8 input
  let b := SinkConcatenation.runCandidateSecond M 132096 a.val
  let t := SinkSoftmaxStages.runCandidateSecond configured 132096 b.val
  have widen : Trace M donorLimits (SinkWidening.candidateSecondCode 8).surfaceBody input a.val :=
    ⟨a.property, SinkWidening.safeCandidateSecond configured 8 input donorLimits
      (by decide) (by decide +kernel) (by decide +kernel)⟩
  have pack : Trace M donorLimits (SinkConcatenation.candidateSecondCode 132096).surfaceBody a.val b.val :=
    ⟨b.property, SinkConcatenation.safeCandidateSecond M 132096 a.val donorLimits
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have normalize : Trace M donorLimits (SinkSoftmaxStages.candidateSecondCode 132096).surfaceBody b.val t.val :=
    ⟨t.property, SinkSoftmaxStages.safeCandidateSecond configured 132096 b.val donorLimits
      (by decide +kernel) (by decide +kernel)⟩
  have scores : MemoryAs a.val "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) := by
    intro i live
    exact (SinkWidening.frameCandidateSecond configured 8 input "candidate_vmasked_fill_3" i (Or.inl (by decide))).trans
      (source_memory (names := names) (by decide +kernel) score i live)
  have sinkWords := SinkLogits.second_sink configured input (source_memory (names := names) (by decide +kernel) sink)
  have joined : MemoryAs b.val "candidate_vcat_5" 132096 logitCell := by
    intro i live
    have observed := SinkConcatenation.candidateSecond_at M 132096 a.val i live (fun p w => cast_same _ p .real w)
      (fun _ => rfl)
    exact observed.trans (packed_word a.val "candidate_vmasked_fill_3" "candidate_vto_copy_28" i scores sinkWords)
  have kept : MemoryAs t.val "candidate_vcat_5" 132096 logitCell := fun i live =>
    (SinkSoftmaxStages.frameCandidateSecond configured 132096 b.val "candidate_vcat_5" i (Or.inl (by decide))).trans
      (joined i live)
  have ran := pin (widen.concat (pack.concat normalize)) source
  have agrees : M = model rest :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.sink_model (withBf16Sums rest)
  have transported : Trace (model rest) donorLimits ((donorBody.drop 386).take 21) input t.val :=
    Eq.mp (congrArg (fun backend => Trace backend donorLimits ((donorBody.drop 386).take 21) input t.val)
      agrees) ran
  exact ⟨relabel names t.val, CandidateSecondNormalizeSource.transport (model rest) s t.val transported,
    target_memory (names := names) (by decide +kernel) kept,
    target_memory (names := names) (by decide +kernel) (readback configured b.val joined)⟩

#axiomsClean source
#axiomsClean readback
#axiomsClean execute

end second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization
