import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidateMiddleDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.CandidateMiddleBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidatePreparation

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
open MiddleSource (candidateNames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.WitnessInput (bounds)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

private abbrev source := Kernels.candidate.surfaceBody
private abbrev donor :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private theorem sink_source : (donor.drop 80).take 10 = (source.drop 80).take 10 := rfl

theorem keep_memory {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {width : Nat} {word : Nat → Cell Word}
    (run : Trace M bounds code s t) (absent : code.all (InputFrame.avoids r) = Bool.true)
    (known : MemoryAs s r width word) : MemoryAs t r width word :=
  fun i inside => (InputFrame.preserved M r i code absent s t run.ran).trans (known i inside)

private theorem prep_at_source {s : State Word} (known : Prepared "candidate_" s)
    (t : State Word) (same : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_7" → r ≠ "candidate_vto_copy_14" →
      t.mem r i = s.mem r i) : Prepared "candidate_" (relabel candidateNames.symm t) := by
  have stable (r : RegionName) (a : r ≠ "candidate_vmul_7") (b : r ≠ "candidate_vto_copy_14") :
      ∀ i, t.mem r i = s.mem r i := fun i => same r i a b
  exact ⟨source_memory (by decide +kernel) (memory (stable "input0" (by decide) (by decide)) known.tokens),
    source_memory (by decide +kernel) (memory (stable "candidate_vto_copy" (by decide) (by decide)) known.queryWeight),
    source_memory (by decide +kernel) (memory (stable "candidate_vto_copy_1" (by decide) (by decide)) known.queryGain),
    source_memory (by decide +kernel) (memory (stable "candidate_vto_copy_2" (by decide) (by decide)) known.queryHeads),
    source_memory (by decide +kernel) (memory (stable "candidate_vto_copy_3" (by decide) (by decide)) known.keyWeight),
    source_memory (by decide +kernel) (memory (stable "candidate_vto_copy_4" (by decide) (by decide)) known.keyGain),
    source_memory (by decide +kernel) (memory (stable "candidate_vto_copy_5" (by decide) (by decide)) known.keyHeads),
    source_memory (by decide +kernel) (memory (stable "candidate_vto_copy_6" (by decide) (by decide)) known.outputWeight)⟩

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbed : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord
  latent : MemoryAs s "candidate_vto_copy_21" 131072 (fun _ => bf ScoreWitness.keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)

theorem prepare (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (Model.backend rest) bounds (source.take 329) s t ∧ Ready t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) := by
  let extended := withKeyWidth (Model.before_key_width rest)
  obtain ⟨a, initial, packed, rawSink⟩ := ProjectionPrefix.candidate extended s inputs sink
  obtain ⟨b, sinkRun, sinkWords, frame⟩ := SinkSource.candidate_trace (withKeyWidth rest) bounds a
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rawSink
  rw [Model.sink_model rest, sink_source] at sinkRun
  obtain ⟨d, original, score, ready⟩ := CandidateMiddleDonor.execute rest
    (relabel candidateNames.symm b) (prep_at_source packed b frame)
  let t := relabel candidateNames d
  have mid : Trace (Model.backend rest) bounds ((source.drop 90).take 239) b t :=
    MiddleSource.candidate_source.transfer_trace (Model.backend rest) bounds b d
      original.ran (CandidateMiddleBounds.safe (Model.backend rest) _ original.safe)
  have keepWeight : MemoryAs b "candidate_vto_copy_6" 524288 (fun _ => bf plus16) :=
    memory (fun i => frame "candidate_vto_copy_6" i (by decide) (by decide)) packed.outputWeight
  have at90 := concatenate_prefix (body := source) initial sinkRun
  refine ⟨t, concatenate_prefix (body := source) at90 mid, ?_, target_memory (by decide +kernel) score⟩
  exact ⟨target_memory (by decide +kernel) ready.queryRotation,
    target_memory (by decide +kernel) ready.keyRotation,
    target_memory (by decide +kernel) ready.absorbedQuery,
    target_memory (by decide +kernel) ready.keyLatent,
    target_memory (by decide +kernel) ready.keyHeads,
    keep_memory mid (by decide +kernel) keepWeight,
    keep_memory mid (by decide +kernel) sinkWords⟩


#axiomsClean prepare

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidatePreparation
