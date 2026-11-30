import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.CandidateInputs
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate14 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤262144) (s : State Word)
    (read0 : 524288≤b "input0")
    (written : n≤b "candidate_vneg") :
    ∃ x, StepResult rest b (widthCandidate14 n).surfaceBody "candidate_vneg" n s x
      (fun x => ∀ (i : HalfCoordinate), positionHalf i<n →
        x.mem "candidate_vneg" (positionHalf i) =
      bfCell (bfRead s "input0" (inputLayout (lane i Bool.true))).neg) := by
  let result := runCandidate14 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate14 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate14 (tailRest rest) n s b read0 fits written⟩
  · intro i observedInBounds
    exact candidate_neg14 rest n s i observedInBounds

theorem launchCandidate14 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 524288≤b "input0")
    (written : 262144≤b "candidate_vneg") :
    ∃ x, StepResult rest b candidate14.surfaceBody "candidate_vneg" 262144 s x
      (fun x => ∀ (i : HalfCoordinate),
        x.mem "candidate_vneg" (positionHalf i) =
      bfCell (bfRead s "input0" (inputLayout (lane i Bool.true))).neg) := by
  rw [← widthCandidate14_exact]
  obtain ⟨x,step⟩ := launchAt rest b 262144 (Nat.le_refl _) s read0 written
  exact ⟨x,step.trace,step.frame,fun i=>step.values i (positionHalf_bound i)⟩

#axiomsClean launchCandidate14
end
end VeriTile.Triton.FP.RopeLayout.Interleave
