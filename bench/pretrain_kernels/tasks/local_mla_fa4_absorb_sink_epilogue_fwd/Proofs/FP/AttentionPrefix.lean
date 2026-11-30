import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CandidateSecondBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.LogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ValueStages
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidateSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.AttentionPrefix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidatePreparation (Ready)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.WitnessInput.bounds
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev score := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {width : Nat} {word : Nat → Cell Word}
    (trace : Trace M bounds code s t) (absent : code.all (InputFrame.avoids r) = Bool.true)
    (known : MemoryAs s r width word) : MemoryAs t r width word :=
  fun i inside => (InputFrame.preserved M r i code absent s t trace.ran).trans (known i inside)

private theorem keep_zero {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {width : Nat}
    (trace : Trace M bounds code s t) (absent : code.all (InputFrame.avoids r) = Bool.true)
    (known : ValueReadback.ZeroProducts s r width) : ValueReadback.ZeroProducts t r width := by
  intro i inside
  rw [InputFrame.preserved M r i code absent s t trace.ran]
  exact known i inside

private theorem second_scores (rest : Algebra Word) (s : State Word) (ready : Ready s) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((body.drop 364).take 59) s t ∧
      ValueStages.Scores t "candidate_vmasked_fill_3" := by
  let names := CandidateBindings.secondScoresNames
  let base := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.before_key_width
    (EpilogueWords.with_log_and_exp rest)
  obtain ⟨a, ran, words, _⟩ := CandidateSecond.masked base (relabel names.symm s)
    (source_memory (by decide +kernel) ready.query) (source_memory (by decide +kernel) ready.key)
    (source_memory (by decide +kernel) ready.absorbed) (source_memory (by decide +kernel) ready.latent)
  exact ⟨relabel names a, CandidateBindings.secondScores.transfer_trace (EpilogueWords.backend rest) bounds
    s a ran.ran (CandidateSecondBounds.safe (EpilogueWords.backend rest) _ ran.safe),
    target_memory (by decide +kernel) words⟩

structure PrefixData (s : State Word) : Prop where
  first : ValueReadback.ZeroProducts s "candidate_vmm_4" 524288
  second : ValueReadback.ZeroProducts s "candidate_vmm_6" 524288
  reduced : ∀ g : Fin 8, s.mem "candidate_vlogsumexp" (g.val * 128) = fp score
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrelude.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds (body.take 458) s t ∧ PrefixData t := by
  obtain ⟨a, initial, readyA, scoreA⟩ := ValueStages.prepare rest s input sink
  obtain ⟨b, weightA, narrowedA⟩ := ValueStages.first_weights rest a scoreA
  obtain ⟨c, valueA, first⟩ := ValueStages.first_value rest b narrowedA
    (keep weightA (by decide +kernel) readyA.latent)
  have firstPart := weightA.concat valueA
  obtain ⟨d, lseA, reduced⟩ := LogSumExp.first rest bounds c
    (keep firstPart (by decide +kernel) scoreA) (by decide +kernel) (by decide +kernel)
  have throughLse := firstPart.concat lseA
  have readyD : Ready d := ⟨keep throughLse (by decide +kernel) readyA.query,
    keep throughLse (by decide +kernel) readyA.key, keep throughLse (by decide +kernel) readyA.absorbed,
    keep throughLse (by decide +kernel) readyA.latent, keep throughLse (by decide +kernel) readyA.keyHeads,
    keep throughLse (by decide +kernel) readyA.outputWeights, keep throughLse (by decide +kernel) readyA.sink⟩
  obtain ⟨e, scoreRun, scoreE⟩ := second_scores rest d readyD
  obtain ⟨f, weightB, narrowedB⟩ := ValueStages.second_weights rest e scoreE
  have scoring := scoreRun.concat weightB
  obtain ⟨g, valueB, second⟩ := ValueStages.second_value rest f narrowedB
    (keep scoring (by decide +kernel) readyD.latent)
  obtain ⟨t, lseB⟩ := LogSumExp.second rest bounds g (by decide +kernel) (by decide +kernel)
  have later := scoring.concat (valueB.concat lseB)
  have savedFirst := keep_zero (lseA.concat later) (by decide +kernel) first
  have savedReduced (head : Fin 8) : t.mem "candidate_vlogsumexp" (head.val * 128) = fp score := by
    rw [InputFrame.preserved (EpilogueWords.backend rest) "candidate_vlogsumexp" _
      _ (by decide +kernel) d t later.ran]
    exact reduced head
  have t345 := concatenate_prefix (body := body) initial weightA
  have t353 := concatenate_prefix (body := body) t345 valueA
  have t364 := concatenate_prefix (body := body) t353 lseA
  have t423 := concatenate_prefix (body := body) t364 scoreRun
  have t439 := concatenate_prefix (body := body) t423 weightB
  have t447 := concatenate_prefix (body := body) t439 valueB
  refine ⟨t, concatenate_prefix (body := body) t447 lseB, ⟨savedFirst,
    keep_zero lseB (by decide +kernel) second, savedReduced, keep later (by decide +kernel) readyD.sink,
    keep later (by decide +kernel) readyD.keyHeads, keep later (by decide +kernel) readyD.outputWeights⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.AttentionPrefix
