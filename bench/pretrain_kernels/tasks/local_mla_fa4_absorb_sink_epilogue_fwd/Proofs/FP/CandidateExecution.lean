import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ScalePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CandidateOutput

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

private theorem source_end : (source.drop 524).take 12 = source.drop 524 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrelude.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds source s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, first, data⟩ := scale_prefix rest s input sink
  obtain ⟨b, narrowed, zero⟩ := ScaleSequence.narrow rest a data.zero
  obtain ⟨c, heads, values⟩ := apply_heads rest b zero (EpilogueFrame.region narrowed (by decide +kernel) data.keys)
  obtain ⟨t, tail, word⟩ := project rest c values
    (EpilogueFrame.region (narrowed.concat heads) (by decide +kernel) data.weights)
  have p520 := concatenate_prefix (body := source) first narrowed
  have p524 := concatenate_prefix (body := source) p520 heads
  rw [source_end] at tail
  exact ⟨t, concatenate_tail (body := source) p524 tail, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateExecution
