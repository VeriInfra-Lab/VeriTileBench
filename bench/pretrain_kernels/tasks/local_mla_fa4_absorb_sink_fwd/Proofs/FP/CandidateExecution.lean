import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidateSecondBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidateSuffixDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CandidateSecond
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs FirstHeadRows fp bf newCausalWord weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad
open ProjectionPrelude (Inputs Prepared)
open NormalizationWords (withKeyWidth)
open WitnessFrames (memory concatenate_prefix concatenate_tail)
open RenamedMemory (source_memory target_memory)
open CandidatePreparation (Ready prepare keep_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.WitnessInput (bounds)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

private abbrev source := Kernels.candidate.surfaceBody
private theorem first_dot (rest : Algebra Word) (s : State Word)
    (weights : FirstHeadRows s "candidate_vto_copy_27" 8 (fun j => bf (weight16 j)))
    (latent : MemoryAs s "candidate_vto_copy_21" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (Model.backend rest) bounds ((source.drop 355).take 8) s t ∧ ValueDot64.FirstValueRows t := by
  let names := CandidateTailBinding.firstValueNames
  let seed := relabel names.symm s
  have w : FirstHeadRows seed "candidate_vto_copy_24" 8 (fun j => bf (weight16 j)) := by
    intro g j
    change s.mem (names.regions "candidate_vto_copy_24") _ = _
    rw [show names.regions "candidate_vto_copy_24" = "candidate_vto_copy_27" by decide +kernel]
    exact weights g j
  obtain ⟨a, ran, words, _⟩ := ValueDot64.execute (Model.primitive rest) (sourceBounds names bounds)
    seed w (source_memory (by decide +kernel) latent)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names a, CandidateTailBinding.firstValue.transfer_trace (Model.backend rest) bounds s a ran.ran ran.safe,
    fun g j => by
      rw [← show names.regions "candidate_vmm_4" = "candidate_vmm_4" by decide +kernel, relabel_mem]
      exact words g j⟩

private theorem second_scores (rest : Algebra Word) (s : State Word) (ready : Ready s) :
    ∃ t, Trace (Model.backend rest) bounds ((source.drop 363).take 59) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) := by
  let names := CandidateTailBinding.secondScoreNames
  obtain ⟨a, ran, words, _⟩ := CandidateSecond.masked (Model.before_key_width rest) (relabel names.symm s)
    (source_memory (by decide +kernel) ready.query) (source_memory (by decide +kernel) ready.key)
    (source_memory (by decide +kernel) ready.absorbed) (source_memory (by decide +kernel) ready.latent)
  exact ⟨relabel names a, CandidateTailBinding.secondScore.transfer_trace (Model.backend rest) bounds s a ran.ran
    (CandidateSecondBounds.safe (Model.backend rest) _ ran.safe),
    target_memory (by decide +kernel) words⟩

private theorem finish (rest : Algebra Word) (s : State Word)
    (first : ValueDot64.FirstValueRows s)
    (heads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
      bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)))
    (outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (Model.backend rest) bounds ((source.drop 448).take 29) s t ∧ t.mem "out" 0 = bf plus16 := by
  let names := CandidateTailBinding.suffixNames
  let seed := relabel names.symm s
  have value : ValueDot64.FirstValueRows seed := by
    intro g j
    change s.mem (names.regions "candidate_vmm_4") _ = _
    rw [show names.regions "candidate_vmm_4" = "candidate_vmm_4" by decide +kernel]
    exact first g j
  obtain ⟨a, ran, word⟩ := CandidateSuffixDonor.execute (Model.primitive rest) (sourceBounds names bounds) seed
    (by constructor <;> decide +kernel) value (source_memory (by decide +kernel) heads)
    (source_memory (by decide +kernel) outputWeights)
  exact ⟨relabel names a, CandidateTailBinding.suffix.transfer_trace (Model.backend rest) bounds s a ran.ran ran.safe,
    by rw [← show names.regions "out" = "out" by decide +kernel, relabel_mem, word]⟩

private theorem source_end : (source.drop 448).take 29 = source.drop 448 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (Model.backend rest) bounds source s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, initial, ready, scores⟩ := prepare rest s inputs sink
  obtain ⟨b, norm1, weights⟩ := CandidateNormalization.first rest a scores ready.sink
  obtain ⟨c, values, first⟩ := first_dot rest b weights (keep_memory norm1 (by decide +kernel) ready.latent)
  have firstTail := norm1.concat values
  have readyC : Ready c :=
    ⟨keep_memory firstTail (by decide +kernel) ready.query,
     keep_memory firstTail (by decide +kernel) ready.key,
     keep_memory firstTail (by decide +kernel) ready.absorbed,
     keep_memory firstTail (by decide +kernel) ready.latent,
     keep_memory firstTail (by decide +kernel) ready.keyHeads,
     keep_memory firstTail (by decide +kernel) ready.outputWeights,
     keep_memory firstTail (by decide +kernel) ready.sink⟩
  obtain ⟨d, score2, scores2⟩ := second_scores rest c readyC
  obtain ⟨e, norm2, _⟩ := CandidateNormalization.second rest d scores2 (keep_memory score2 (by decide +kernel) readyC.sink)
  have secondTail := score2.concat norm2
  have firstE : ValueDot64.FirstValueRows e := fun g j =>
    (InputFrame.preserved (Model.backend rest) "candidate_vmm_4" _ _ (by decide +kernel) c e secondTail.ran).trans
      (first g j)
  obtain ⟨t, tail, word⟩ := finish rest e firstE (keep_memory secondTail (by decide +kernel) readyC.keyHeads)
    (keep_memory secondTail (by decide +kernel) readyC.outputWeights)
  rw [source_end] at tail
  have at355 := concatenate_prefix (body := source) initial norm1
  have at363 := concatenate_prefix (body := source) at355 values
  have at422 := concatenate_prefix (body := source) at363 score2
  have at448 := concatenate_prefix (body := source) at422 norm2
  exact ⟨t, concatenate_tail (body := source) at448 tail, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateExecution
