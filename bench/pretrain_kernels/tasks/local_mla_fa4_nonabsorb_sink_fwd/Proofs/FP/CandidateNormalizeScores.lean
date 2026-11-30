import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkTailSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkScratchWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.RotaryExecutionLayout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateNormalizeScores

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp newCausalWord firstProbability)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkProbability (FirstRows)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.RotaryExecution (one_write)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem at_source {M : Algebra Word} {limits : RegionName → Nat} {s t : State Word}
    {body source : List ComputeStmt} (ran : Trace M limits body s t) (same : body = source) :
    Trace M limits source s t := same ▸ ran


structure FirstCapacity (limits : RegionName → Nat) : Prop where
  sink : 8 ≤ limits "candidate_vto_copy_14"
  widened : 8 ≤ limits "candidate_vto_copy_24"
  scores : 131072 ≤ limits "candidate_vmasked_fill_2"
  joined : 132096 ≤ limits "candidate_vcat_4"
  probabilities : 132096 ≤ limits "candidate_vsoftmax"

private def firstWritesAt (rows : Nat) : List (RegionName × Nat) := [("candidate_vto_copy_24", 8),
  ("candidate_vcat_4", rows), ("candidate_vsoftmax", rows)]

abbrev firstWrites : List (RegionName × Nat) := firstWritesAt 132096

private theorem first_body :
    (SinkWidening.candidateFirstCode 8).surfaceBody ++
      ((SinkConcatenation.candidateFirstCode 132096).surfaceBody ++
        (SinkSoftmaxStages.candidateFirstCode 132096).surfaceBody) =
      (Kernels.candidate.surfaceBody.drop 320).take 21 := by
  rw [SinkTailSource.candidate_first_sink, SinkTailSource.candidate_first_concat,
    SinkTailSource.candidate_first_softmax]
  rfl

attribute [local irreducible] SinkWidening.runCandidateFirst SinkConcatenation.runCandidateFirst
  SinkSoftmaxStages.runCandidateFirst in
private theorem first_at (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (capacity : FirstCapacity limits) (rows : Nat) (complete : 132096 ≤ rows)
    (storeJoined : rows ≤ limits "candidate_vcat_4")
    (storeProbabilities : rows ≤ limits "candidate_vsoftmax")
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) limits ((SinkWidening.candidateFirstCode 8).surfaceBody ++
      ((SinkConcatenation.candidateFirstCode rows).surfaceBody ++
        (SinkSoftmaxStages.candidateFirstCode rows).surfaceBody)) s t ∧
      FirstRows t "candidate_vsoftmax" (fun i => fp (firstProbability i)) ∧ Frames (firstWritesAt rows) s t := by
  let M := SinkPreparation.model rest
  let widened := SinkWidening.runCandidateFirst rest 8 s
  have ranWiden : Trace M limits (SinkWidening.candidateFirstCode 8).surfaceBody s widened.val :=
    ⟨widened.property, SinkWidening.safeCandidateFirst rest 8 s limits (Nat.le_refl _) capacity.sink capacity.widened⟩
  have sinkWords : MemoryAs widened.val "candidate_vto_copy_24" 8 (fun _ => fp negativeInfinity) :=
    SinkLogits.first_sink rest s sink
  have frameWiden := SinkWidening.frameCandidateFirst rest 8 s
  have keptScores : MemoryAs widened.val "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) := by
    intro i inside
    exact (frameWiden "candidate_vmasked_fill_2" i (Or.inl (by decide))).trans (scores i inside)
  let packed := SinkConcatenation.runCandidateFirst M rows widened.val
  have ranPack : Trace M limits (SinkConcatenation.candidateFirstCode rows).surfaceBody widened.val packed.val :=
    ⟨packed.property, SinkConcatenation.safeCandidateFirst M rows widened.val limits capacity.scores
      capacity.widened storeJoined⟩
  have logits := SinkLogits.first_concatenation_at rest rows widened.val complete keptScores sinkWords
  let result := SinkSoftmaxStages.runCandidateFirst rest rows packed.val
  have ranSoftmax : Trace M limits (SinkSoftmaxStages.candidateFirstCode rows).surfaceBody packed.val result.val :=
    ⟨result.property, SinkSoftmaxStages.safeCandidateFirst rest rows packed.val limits capacity.joined storeProbabilities⟩
  have words : FirstRows result.val "candidate_vsoftmax" (fun i => fp (firstProbability i)) :=
    SinkScratchWords.first_row_at rest rows packed.val complete logits
  have framePack := SinkConcatenation.frameCandidateFirst M rows widened.val
  have frameSoftmax := SinkSoftmaxStages.frameCandidateFirst rest rows packed.val
  exact ⟨result.val, ranWiden.concat (ranPack.concat ranSoftmax), words,
    (one_write frameWiden).append ((one_write framePack).append (one_write frameSoftmax))⟩

theorem first (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (capacity : FirstCapacity limits)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) limits ((Kernels.candidate.surfaceBody.drop 320).take 21) s t ∧
      FirstRows t "candidate_vsoftmax" (fun i => fp (firstProbability i)) ∧ Frames firstWrites s t := by
  obtain ⟨t, ran, observed, frame⟩ :=
    first_at rest limits s capacity 132096 (Nat.le_refl _) capacity.joined capacity.probabilities scores sink
  exact ⟨t, at_source ran first_body, observed, frame⟩

#axiomsClean first


structure SecondCapacity (limits : RegionName → Nat) : Prop where
  sink : 8 ≤ limits "candidate_vto_copy_14"
  widened : 8 ≤ limits "candidate_vto_copy_28"
  scores : 131072 ≤ limits "candidate_vmasked_fill_3"
  joined : 132096 ≤ limits "candidate_vcat_5"
  probabilities : 132096 ≤ limits "candidate_vsoftmax_1"

private def secondWritesAt (rows : Nat) : List (RegionName × Nat) := [("candidate_vto_copy_28", 8),
  ("candidate_vcat_5", rows), ("candidate_vsoftmax_1", rows)]

abbrev secondWrites : List (RegionName × Nat) := secondWritesAt 132096

private theorem second_body :
    (SinkWidening.candidateSecondCode 8).surfaceBody ++
      ((SinkConcatenation.candidateSecondCode 132096).surfaceBody ++
        (SinkSoftmaxStages.candidateSecondCode 132096).surfaceBody) =
      (Kernels.candidate.surfaceBody.drop 386).take 21 := by
  rw [SinkTailSource.candidate_second_sink, SinkTailSource.candidate_second_concat,
    SinkTailSource.candidate_second_softmax]
  rfl

attribute [local irreducible] SinkWidening.runCandidateSecond SinkConcatenation.runCandidateSecond
  SinkSoftmaxStages.runCandidateSecond in
private theorem second_at (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (capacity : SecondCapacity limits) (rows : Nat) (complete : 132096 ≤ rows)
    (storeJoined : rows ≤ limits "candidate_vcat_5")
    (storeProbabilities : rows ≤ limits "candidate_vsoftmax_1")
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) limits ((SinkWidening.candidateSecondCode 8).surfaceBody ++
      ((SinkConcatenation.candidateSecondCode rows).surfaceBody ++
        (SinkSoftmaxStages.candidateSecondCode rows).surfaceBody)) s t ∧
      FirstRows t "candidate_vsoftmax_1" (fun i => fp (firstProbability i)) ∧ Frames (secondWritesAt rows) s t := by
  let M := SinkPreparation.model rest
  let widened := SinkWidening.runCandidateSecond rest 8 s
  have ranWiden : Trace M limits (SinkWidening.candidateSecondCode 8).surfaceBody s widened.val :=
    ⟨widened.property, SinkWidening.safeCandidateSecond rest 8 s limits (Nat.le_refl _) capacity.sink capacity.widened⟩
  have sinkWords : MemoryAs widened.val "candidate_vto_copy_28" 8 (fun _ => fp negativeInfinity) :=
    SinkLogits.second_sink rest s sink
  have frameWiden := SinkWidening.frameCandidateSecond rest 8 s
  have keptScores : MemoryAs widened.val "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) := by
    intro i inside
    exact (frameWiden "candidate_vmasked_fill_3" i (Or.inl (by decide))).trans (scores i inside)
  let packed := SinkConcatenation.runCandidateSecond M rows widened.val
  have ranPack : Trace M limits (SinkConcatenation.candidateSecondCode rows).surfaceBody widened.val packed.val :=
    ⟨packed.property, SinkConcatenation.safeCandidateSecond M rows widened.val limits capacity.scores
      capacity.widened storeJoined⟩
  have logits := SinkLogits.second_concatenation_at rest rows widened.val complete keptScores sinkWords
  let result := SinkSoftmaxStages.runCandidateSecond rest rows packed.val
  have ranSoftmax : Trace M limits (SinkSoftmaxStages.candidateSecondCode rows).surfaceBody packed.val result.val :=
    ⟨result.property, SinkSoftmaxStages.safeCandidateSecond rest rows packed.val limits capacity.joined storeProbabilities⟩
  have words : FirstRows result.val "candidate_vsoftmax_1" (fun i => fp (firstProbability i)) :=
    SinkScratchWords.second_row_at rest rows packed.val complete logits
  have framePack := SinkConcatenation.frameCandidateSecond M rows widened.val
  have frameSoftmax := SinkSoftmaxStages.frameCandidateSecond rest rows packed.val
  exact ⟨result.val, ranWiden.concat (ranPack.concat ranSoftmax), words,
    (one_write frameWiden).append ((one_write framePack).append (one_write frameSoftmax))⟩

theorem second (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (capacity : SecondCapacity limits)
    (scores : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)))
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) limits ((Kernels.candidate.surfaceBody.drop 386).take 21) s t ∧
      FirstRows t "candidate_vsoftmax_1" (fun i => fp (firstProbability i)) ∧ Frames secondWrites s t := by
  obtain ⟨t, ran, observed, frame⟩ :=
    second_at rest limits s capacity 132096 (Nat.le_refl _) capacity.joined capacity.probabilities scores sink
  exact ⟨t, at_source ran second_body, observed, frame⟩

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.CandidateNormalizeScores
