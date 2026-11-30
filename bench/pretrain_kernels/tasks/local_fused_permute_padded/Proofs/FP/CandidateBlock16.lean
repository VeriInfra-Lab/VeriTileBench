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


def candidate_block16_code : List ComputeStmt := stageCandidate16.surfaceBody ++ stageCandidate17.surfaceBody ++ stageCandidate18.surfaceBody ++ stageCandidate19.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runCandidate16 runCandidate17 runCandidate18 runCandidate19 in
theorem candidate_block16 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s15 : State Word) (copied : NegativeCopies s15) :
    ∃ t, Trace (model rest) b candidate_block16_code s15 t ∧ NegativeCopies t := by
  obtain ⟨s16,t16,f16⟩ := traceCandidate16 rest b c s15
  obtain ⟨s17,t17,f17⟩ := traceCandidate17 rest b c s16
  obtain ⟨s18,t18,f18⟩ := traceCandidate18 rest b c s17
  obtain ⟨s19,t19,f19⟩ := traceCandidate19 rest b c s18
  refine ⟨s19,?_,?_⟩
  · simpa only [candidate_block16_code,List.append_assoc] using t16.concat (t17.concat (t18.concat (t19)))
  · intro j
    rw [f19 "candidate_vto_copy_5" j.val (by decide), f18 "candidate_vto_copy_5" j.val (by decide), f17 "candidate_vto_copy_5" j.val (by decide), f16 "candidate_vto_copy_5" j.val (by decide)]
    exact copied j

#axiomsClean candidate_block16

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
