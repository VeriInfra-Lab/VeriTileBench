import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.NarrowBounded
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Prefix
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail7
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.RankTail8
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Safety1

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 negativeInput)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

def indexCode : List ComputeStmt :=
  stageCandidate7.surfaceBody ++ stageCandidate8.surfaceBody ++ stageCandidate9.surfaceBody

attribute [local irreducible] runCandidate9 in
theorem route_indices (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word)
    (weights : RouteWeights s) (input : Activations s "candidate_vto_copy_1") :
    ∃ out, Trace (model rest) b indexCode s out ∧ RouteWeights out ∧ Activations out "candidate_vto_copy_1" := by
  obtain ⟨v,sortV,frameV⟩ := executeRank7 rest s b c.route c.sortedValues
  obtain ⟨i,sortI,frameI⟩ := executeRank8 rest v b c.route c.sortedIndices
  let out := runCandidate9 rest 1536 i
  have trace : Trace (model rest) b stageCandidate9.surfaceBody i out.val := by
    rw [←widthCandidate9_exact]
    exact ⟨out.property,safeCandidate9 rest 1536 i b c.sortedIndices (by decide) c.tokenIndices⟩
  have frame (r : RegionName) (j : Nat)
      (kept : r≠"candidate_vremainder" ∧ r≠"candidate_vsort_index" ∧ r≠"candidate_vsort_value") :
      out.val.mem r j=s.mem r j := by
    rw [frameCandidate9 rest 1536 i r j (Or.inl kept.1),
        frameI r j (Or.inl kept.2.1),frameV r j (Or.inl kept.2.2)]
  refine ⟨out.val,sortV.concat (sortI.concat trace),?_,?_⟩
  · intro j
    rw [frame "candidate_vto_copy" j.val (by decide)]
    exact weights j
  · intro j
    rw [frame "candidate_vto_copy_1" j.val (by decide)]
    exact input j

#axiomsClean route_indices
end
end VeriTile.Triton.FP.PermuteProbabilityPair
