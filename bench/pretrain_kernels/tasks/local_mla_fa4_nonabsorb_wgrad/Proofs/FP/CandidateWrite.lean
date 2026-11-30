import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateBackwardSource.FinalOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateWeightTail

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.CandidateWrite

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward (Both backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

private theorem donor_tail :
    CandidateBackwardSource.donorBody.drop 515 =
      CandidateBackwardSource.slice CandidateBackwardSource.donorBody 515 52 := rfl

private theorem target_tail :
    CandidateBackwardSource.slice CandidateBackwardSource.targetBody 475 52 =
      CandidateBackwardSource.targetBody.drop 475 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (ready : Both (relabel CandidateBackwardSource.names.symm s)) :
    ∃ t, Trace (backend rest) WitnessInput.bounds (Kernels.candidate.surfaceBody.drop 475) s t ∧
      t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, stored, found⟩ := local_mla_fa4_nonabsorb_sink_wgrad.WeightTailExecution.finish rest
    (relabel CandidateBackwardSource.names.symm s) ready
  have checked := CandidateBackwardSource.FinalOutput.transport (backend rest) s t (pin stored donor_tail)
  exact ⟨relabel CandidateBackwardSource.names t, pin checked target_tail, (relabel_mem CandidateBackwardSource.names t "out" 0).trans found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.CandidateWrite
