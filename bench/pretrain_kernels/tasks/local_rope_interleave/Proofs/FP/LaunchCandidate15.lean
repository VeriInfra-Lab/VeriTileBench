import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.CandidateStack
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate15 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤524288) (s : State Word)
    (read0 : 262144≤b "candidate_vneg")
    (read1 : 524288≤b "input0")
    (written : n≤b "candidate_vstack") :
    ∃ x, StepResult rest b (widthCandidate15 n).surfaceBody "candidate_vstack" n s x
      (fun x => ∀ (i : HalfCoordinate) (odd : Bool), positionLayout (lane i odd)<n →
        bfRead x "candidate_vstack" (positionLayout (lane i odd)) =
      if odd then bfRead s "input0" (inputLayout (lane i Bool.false))
      else bfRead s "candidate_vneg" (positionHalf i)) := by
  let result := runCandidate15 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate15 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate15 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i odd observedInBounds
    exact candidate_stack15 rest n s i odd observedInBounds

theorem launchCandidate15 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 262144≤b "candidate_vneg")
    (read1 : 524288≤b "input0")
    (written : 524288≤b "candidate_vstack") :
    ∃ x, StepResult rest b candidate15.surfaceBody "candidate_vstack" 524288 s x
      (fun x => ∀ (i : HalfCoordinate) (odd : Bool),
        bfRead x "candidate_vstack" (positionLayout (lane i odd)) =
      if odd then bfRead s "input0" (inputLayout (lane i Bool.false))
      else bfRead s "candidate_vneg" (positionHalf i)) := by
  rw [← widthCandidate15_exact]
  obtain ⟨x,step⟩ := launchAt rest b 524288 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun i odd=>step.values i odd (positionLayout_bound (lane i odd))⟩

#axiomsClean launchCandidate15
end
end VeriTile.Triton.FP.RopeLayout.Interleave
