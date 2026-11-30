import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Permutation
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate19 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤524288) (s : State Word)
    (read0 : 524288≤b "candidate_vcat_1")
    (read1 : 128≤b "candidate_vcat")
    (perm : CorrectPermutation s)
    (written : n≤b "candidate_vindex") :
    ∃ x, StepResult rest b (widthCandidate19 n).surfaceBody "candidate_vindex" n s x
      (fun x => ∀ (i : HalfCoordinate) (high : Bool), inputLayout (outputLane i high)<n →
        x.mem "candidate_vindex" (inputLayout (outputLane i high)) =
      Cell.mk .bf16 ((s.mem "candidate_vcat_1" (positionLayout (lane i high))).read .bf16)) := by
  let result := runCandidate19 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate19 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate19 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i high observedInBounds
    exact candidate_gather19 rest n s i high observedInBounds perm

theorem launchCandidate19 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 524288≤b "candidate_vcat_1")
    (read1 : 128≤b "candidate_vcat")
    (perm : CorrectPermutation s)
    (written : 524288≤b "candidate_vindex") :
    ∃ x, StepResult rest b candidate19.surfaceBody "candidate_vindex" 524288 s x
      (fun x => ∀ (i : HalfCoordinate) (high : Bool),
        x.mem "candidate_vindex" (inputLayout (outputLane i high)) =
      Cell.mk .bf16 ((s.mem "candidate_vcat_1" (positionLayout (lane i high))).read .bf16)) := by
  rw [← widthCandidate19_exact]
  obtain ⟨x,step⟩ := launchAt rest b 524288 (Nat.le_refl _) s read0 read1 perm written
  exact ⟨x,step.trace,step.frame,fun i high=>step.values i high (inputLayout_bound (outputLane i high))⟩

#axiomsClean launchCandidate19
end
end VeriTile.Triton.FP.RopeLayout.Interleave
