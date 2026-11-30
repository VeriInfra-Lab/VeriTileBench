import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CandidateBindings
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CandidatePrefixSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ValueReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ValueStages

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf model witnessRest newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidatePreparation (Ready)
open NormalizationWords (withKeyWidth)
open ValueReadback (ZeroProducts)

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.WitnessInput.bounds
set_option maxRecDepth 25000
set_option maxHeartbeats 19000000

private abbrev target := Kernels.candidate.surfaceBody
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev profile (rest : Algebra Word) :=
  withKeyWidth (VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.before_key_width (EpilogueWords.with_log_and_exp rest))
private abbrev primitive (rest : Algebra Word) := witnessRest (profile rest)

abbrev Scores (s : State Word) (region : RegionName) :=
  MemoryAs s region 131072 (fun i => fp (newCausalWord i))

theorem prepare (rest : Algebra Word) (s : State Word) (input : ProjectionPrelude.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds (target.take 329) s t ∧
      Ready t ∧ Scores t "candidate_vmasked_fill_2" := by
  obtain ⟨t, ran, ready, scores⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidatePreparation.prepare
      (EpilogueWords.with_log_and_exp rest) s input sink
  exact ⟨t, CandidatePrefixSource.transfer (EpilogueWords.backend rest) ran, ready, scores⟩

private theorem first_weights_source :
    (ScoreStage62.code 131072).surfaceBody ++ (ScoreStage63.code 131072).surfaceBody =
      (donor.drop 319).take 16 := rfl

attribute [local irreducible] ScoreStage62.evaluate ScoreStage63.evaluate in
theorem first_weights (rest : Algebra Word) (state : State Word) (score : Scores state "candidate_vmasked_fill_2") :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((target.drop 329).take 16) state t ∧
      MemoryAs t "candidate_vto_copy_26" 131072 SoftmaxReadback.narrowed := by
  let names := CandidateBindings.firstWeightsNames
  let limits := sourceBounds names bounds
  let s := relabel names.symm state
  let a := ScoreStage62.evaluate (primitive rest) 131072 s
  let t := ScoreStage63.evaluate (primitive rest) 131072 a.val
  have inspected : Scores s "candidate_vmasked_fill_2" := source_memory (by decide +kernel) score
  have dry := SoftmaxReadback.first_words (profile rest) 131072 s inspected
  have words := SoftmaxReadback.first_narrowed (primitive rest) 131072 a.val (Nat.le_refl _) dry
  have normalize : Trace (EpilogueWords.backend rest) limits (ScoreStage62.code 131072).surfaceBody s a.val :=
    ⟨a.property, ScoreStage62.safe (primitive rest) 131072 s limits
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have narrow : Trace (EpilogueWords.backend rest) limits (ScoreStage63.code 131072).surfaceBody a.val t.val :=
    ⟨t.property, ScoreStage63.safe (primitive rest) 131072 a.val limits
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have ran := Eq.mp (congrArg (fun code =>
    Trace (EpilogueWords.backend rest) limits code s t.val) first_weights_source)
    (normalize.concat narrow)
  exact ⟨relabel names t.val, CandidateBindings.firstWeights.transfer_trace (EpilogueWords.backend rest) bounds
    state t.val ran.ran ran.safe, target_memory (by decide +kernel) words⟩

theorem first_value (rest : Algebra Word) (s : State Word)
    (weight : MemoryAs s "candidate_vto_copy_26" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_21" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((target.drop 345).take 8) s t ∧
      ZeroProducts t "candidate_vmm_4" 524288 := by
  let names := CandidateBindings.firstValueNames
  let limits := sourceBounds names bounds
  obtain ⟨t, ran, words, _⟩ := ValueReadback.execute_first (primitive rest) limits (relabel names.symm s)
    (source_memory (by decide +kernel) weight) (source_memory (by decide +kernel) latent)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨relabel names t, CandidateBindings.firstValue.transfer_trace (EpilogueWords.backend rest) bounds
    s t ran.ran ran.safe, ?_⟩
  intro i inside
  rw [← show names.regions "candidate_vmm_4" = "candidate_vmm_4" by decide +kernel, relabel_mem]
  exact words i inside

#axiomsClean first_weights
#axiomsClean first_value

private theorem second_weights_source :
    (SecondStage77.code 131072).surfaceBody ++ (SecondStage78.code 131072).surfaceBody =
      (donor.drop 402).take 16 := rfl

attribute [local irreducible] SecondStage77.evaluate SecondStage78.evaluate in
theorem second_weights (rest : Algebra Word) (state : State Word) (score : Scores state "candidate_vmasked_fill_3") :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((target.drop 423).take 16) state t ∧
      MemoryAs t "candidate_vto_copy_31" 131072 SoftmaxReadback.narrowed := by
  let names := CandidateBindings.secondWeightsNames
  let limits := sourceBounds names bounds
  let s := relabel names.symm state
  let a := SecondStage77.evaluate (primitive rest) 131072 s
  let t := SecondStage78.evaluate (primitive rest) 131072 a.val
  have inspected : Scores s "candidate_vmasked_fill_3" := source_memory (by decide +kernel) score
  have dry := SoftmaxReadback.second_words (profile rest) 131072 s inspected
  have words := SoftmaxReadback.second_narrowed (primitive rest) 131072 a.val (Nat.le_refl _) dry
  have normalize : Trace (EpilogueWords.backend rest) limits (SecondStage77.code 131072).surfaceBody s a.val :=
    ⟨a.property, SecondStage77.safe (primitive rest) 131072 s limits
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have narrow : Trace (EpilogueWords.backend rest) limits (SecondStage78.code 131072).surfaceBody a.val t.val :=
    ⟨t.property, SecondStage78.safe (primitive rest) 131072 a.val limits
      (by decide +kernel) (Nat.le_refl _) (by decide +kernel)⟩
  have ran := Eq.mp (congrArg (fun code =>
    Trace (EpilogueWords.backend rest) limits code s t.val) second_weights_source)
    (normalize.concat narrow)
  exact ⟨relabel names t.val, CandidateBindings.secondWeights.transfer_trace (EpilogueWords.backend rest) bounds
    state t.val ran.ran ran.safe, target_memory (by decide +kernel) words⟩

theorem second_value (rest : Algebra Word) (s : State Word)
    (weight : MemoryAs s "candidate_vto_copy_31" 131072 SoftmaxReadback.narrowed)
    (latent : MemoryAs s "candidate_vto_copy_21" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((target.drop 439).take 8) s t ∧
      ZeroProducts t "candidate_vmm_6" 524288 := by
  let names := CandidateBindings.secondValueNames
  let limits := sourceBounds names bounds
  obtain ⟨t, ran, words, _⟩ := ValueReadback.execute_second (primitive rest) limits (relabel names.symm s)
    (source_memory (by decide +kernel) weight) (source_memory (by decide +kernel) latent)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨relabel names t, CandidateBindings.secondValue.transfer_trace (EpilogueWords.backend rest) bounds
    s t ran.ran ran.safe, ?_⟩
  intro i inside
  rw [← show names.regions "candidate_vmm_6" = "candidate_vmm_6" by decide +kernel, relabel_mem]
  exact words i inside

#axiomsClean second_weights
#axiomsClean second_value

#axiomsClean prepare

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ValueStages
