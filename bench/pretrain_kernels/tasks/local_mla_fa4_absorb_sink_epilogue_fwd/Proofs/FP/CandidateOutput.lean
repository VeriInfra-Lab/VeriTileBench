import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.OutputStore
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.HeadOutputZero
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CandidateBindings
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OutputProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf memory_preserve)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section

private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.WitnessInput.bounds
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)
private abbrev source := Kernels.candidate.surfaceBody
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

theorem apply_heads (rest : Algebra Word) (s : State Word)
    (values : MemoryAs s "candidate_vto_copy_34" 4096 (fun _ => bf plus16))
    (keys : MemoryAs s "candidate_vto_copy_5" 1048576 (fun i =>
      bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 520).take 4) s t ∧ HeadOutput.FirstRows t := by
  let names := CandidateBindings.headsNames
  let seed := relabel names.symm s
  have zero (g : Fin 8) (i : Fin 512) : seed.mem "candidate_vcat_2" (g.val * 512 + i.val) = bf plus16 := by
    change s.mem (names.regions "candidate_vcat_2") _ = _
    rw [show names.regions "candidate_vcat_2" = "candidate_vto_copy_34" by decide +kernel]
    exact values _ (by have hg := g.isLt; have hi := i.isLt; omega)
  obtain ⟨a, ran, heads, _⟩ := HeadOutputZero.execute (primitive rest) (sourceBounds names bounds)
    seed zero (source_memory (by decide +kernel) keys)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨relabel names a, CandidateBindings.heads.transfer_trace (EpilogueWords.backend rest) bounds s a ran.ran ran.safe, ?_⟩
  intro g i
  rw [← show names.regions "candidate_vbmm_3" = "candidate_vbmm_3" by decide +kernel, relabel_mem]
  exact heads g i

#axiomsClean apply_heads

private theorem output_pair :
    (donor.drop 435).take 8 ++ (donor.drop 443).take 4 = (donor.drop 435).take 12 := rfl

theorem project (rest : Algebra Word) (s : State Word) (values : HeadOutput.FirstRows s)
    (weights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (EpilogueWords.backend rest) bounds ((source.drop 524).take 12) s t ∧
      t.mem "out" 0 = bf plus16 := by
  let names := CandidateBindings.outputNames
  let seed := relabel names.symm s
  let limits := sourceBounds names bounds
  have v : HeadOutput.FirstRows seed := by
    intro g i
    change s.mem (names.regions "candidate_vbmm_3") _ = _
    rw [show names.regions "candidate_vbmm_3" = "candidate_vbmm_3" by decide +kernel]
    exact values g i
  obtain ⟨a, projected, _, observed⟩ := OutputProjection.runOutputCandidate76 (primitive rest) limits
    seed v (source_memory (by decide +kernel) weights)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, tail, word⟩ := OutputStore.execute (primitive rest) 131072 a limits
    (by decide +kernel) (Nat.le_refl _) (by decide +kernel) (by decide) observed
  have stored := EpilogueFrame.bind tail OutputStage83.code_exact
  have ran := EpilogueFrame.bind (projected.concat stored) output_pair
  exact ⟨relabel names t, CandidateBindings.output.transfer_trace (EpilogueWords.backend rest) bounds s t
    ran.ran ran.safe, by rw [← show names.regions "out" = "out" by decide +kernel, relabel_mem, word]⟩

#axiomsClean project

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateExecution
