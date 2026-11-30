import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.TailBindings
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.CandidateWeightTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateWrite

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward (Both backend)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

private theorem outputName : TailBindings.Candidate.names.regions.symm "out" = "out" := by decide +kernel

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (ready : Both (relabel TailBindings.Candidate.names.symm s)) :
    ∃ t, Trace (backend rest) WitnessInput.bounds (Kernels.candidate.surfaceBody.drop 475) s t ∧
      t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, stored, found⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.WeightTailExecution.finish rest
    (relabel TailBindings.Candidate.names.symm s) ready
  have checked := TailBindings.Candidate.transfer (backend rest) s t stored
  exact ⟨relabel TailBindings.Candidate.names t, checked, by simpa only [relabel, outputName] using found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateWrite
