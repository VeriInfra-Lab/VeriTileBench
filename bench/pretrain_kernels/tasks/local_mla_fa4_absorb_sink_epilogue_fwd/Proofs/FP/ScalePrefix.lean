import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ConcatValueTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ControlSequence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ScaleSequence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf memory_preserve)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback (ZeroProducts)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.WitnessInput.bounds
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)
private abbrev source := Kernels.candidate.surfaceBody
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

structure ScaledData (s : State Word) : Prop where
  zero : MemoryAs s "candidate_vmul_22" 4096 (fun _ => fp zero32)
  keys : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
    bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))
  weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
theorem scale_prefix (rest : Algebra Word) (s : State Word) (input : ProjectionPrelude.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds (source.take 515) s t ∧ ScaledData t := by
  obtain ⟨a, ra, attention⟩ := AttentionPrefix.execute rest s input sink
  obtain ⟨b, rb, values⟩ := concatenate_values rest a attention
  have reduced : LogitReadback.Reduced b "candidate_vlogsumexp" :=
    fun g => (EpilogueFrame.memory rb "candidate_vlogsumexp" (by decide +kernel) _).trans (attention.reduced g)
  obtain ⟨c, rc, logit⟩ := LogitSequence.execute rest b reduced
    (EpilogueFrame.region rb (by decide +kernel) attention.sink)
  obtain ⟨d, rd, factor⟩ := ControlSequence.execute rest c logit
  have keepValues : ZeroProducts d "candidate_vcat_2" 1048576 := by
    intro i inside
    rw [EpilogueFrame.memory (rc.concat rd) "candidate_vcat_2" (by decide +kernel)]
    exact values i inside
  obtain ⟨t, re, zero⟩ := ScaleSequence.execute rest d keepValues factor
  have later := rb.concat (rc.concat (rd.concat re))
  have p463 := concatenate_prefix (body := source) ra rb
  have p488 := concatenate_prefix (body := source) p463 rc
  have p505 := concatenate_prefix (body := source) p488 rd
  exact ⟨t, concatenate_prefix (body := source) p505 re, zero,
    EpilogueFrame.region later (by decide +kernel) attention.keyHeads,
    EpilogueFrame.region later (by decide +kernel) attention.outputWeights⟩

#axiomsClean scale_prefix

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateExecution
