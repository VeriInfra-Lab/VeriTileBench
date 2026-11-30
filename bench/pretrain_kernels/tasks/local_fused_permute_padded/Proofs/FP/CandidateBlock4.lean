import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateTraces0
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateTraces1
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateTraces2
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateTraces3

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 stored_real SignedBF16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 28000000
set_option linter.unusedSimpArgs false


def candidate_block4_code : List ComputeStmt := stageCandidate4.surfaceBody ++ stageCandidate5.surfaceBody ++ stageCandidate6.surfaceBody ++ stageCandidate7.surfaceBody ++ stageCandidate8.surfaceBody ++ stageCandidate9.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runCandidate4 runCandidate5 runCandidate6 runCandidate8 runCandidate9 in
theorem candidate_block4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s3 : State Word) (copied : NegativeCopies s3) :
    ∃ t, Trace (model rest) b candidate_block4_code s3 t ∧ NegativeCopies t := by
  obtain ⟨s4,t4,f4⟩ := traceCandidate4 rest b c s3
  obtain ⟨s5,t5,f5⟩ := traceCandidate5 rest b c s4
  obtain ⟨s6,t6,f6⟩ := traceCandidate6 rest b c s5
  obtain ⟨s7,t7,f7⟩ := executeLoopCandidate7 rest s6 b c.candidate_vto_copy_8 c.candidate_vsum_3
  obtain ⟨s8,t8,f8⟩ := traceCandidate8 rest b c s7
  obtain ⟨s9,t9,f9⟩ := traceCandidate9 rest b c s8
  refine ⟨s9,?_,?_⟩
  · simpa only [candidate_block4_code,List.append_assoc] using t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9)))))
  · intro j
    rw [f9 "candidate_vto_copy_5" j.val (by decide), f8 "candidate_vto_copy_5" j.val (by decide), f7 "candidate_vto_copy_5" j.val (Or.inl (by decide)), f6 "candidate_vto_copy_5" j.val (by decide), f5 "candidate_vto_copy_5" j.val (by decide), f4 "candidate_vto_copy_5" j.val (by decide)]
    exact copied j

#axiomsClean candidate_block4

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
