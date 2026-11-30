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


def candidate_block10_code : List ComputeStmt := stageCandidate10.surfaceBody ++ stageCandidate11.surfaceBody ++ stageCandidate12.surfaceBody ++ stageCandidate13.surfaceBody ++ stageCandidate14.surfaceBody ++ stageCandidate15.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runCandidate10 runCandidate11 runCandidate13 runCandidate14 in
theorem candidate_block10 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s9 : State Word) (copied : NegativeCopies s9) :
    ∃ t, Trace (model rest) b candidate_block10_code s9 t ∧ NegativeCopies t := by
  obtain ⟨s10,t10,f10⟩ := traceCandidate10 rest b c s9
  obtain ⟨s11,t11,f11⟩ := traceCandidate11 rest b c s10
  obtain ⟨s12,t12,f12⟩ := executeLoopCandidate12 rest s11 b c.candidate_vmul_1 c.candidate_vcumsum_2
  obtain ⟨s13,t13,f13⟩ := traceCandidate13 rest b c s12
  obtain ⟨s14,t14,f14⟩ := traceCandidate14 rest b c s13
  obtain ⟨s15,t15,f15⟩ := executeLoopCandidate15 rest s14 b c.candidate_vto_copy_9 c.candidate_vcumsum_3
  refine ⟨s15,?_,?_⟩
  · simpa only [candidate_block10_code,List.append_assoc] using t10.concat (t11.concat (t12.concat (t13.concat (t14.concat (t15)))))
  · intro j
    rw [f15 "candidate_vto_copy_5" j.val (Or.inl (by decide)), f14 "candidate_vto_copy_5" j.val (by decide), f13 "candidate_vto_copy_5" j.val (by decide), f12 "candidate_vto_copy_5" j.val (Or.inl (by decide)), f11 "candidate_vto_copy_5" j.val (by decide), f10 "candidate_vto_copy_5" j.val (by decide)]
    exact copied j

#axiomsClean candidate_block10

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
