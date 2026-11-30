import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.CandidateWord17
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate17 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤524288) (s : State Word)
    (read0 : 524288≤b "candidate_vmul_5")
    (read1 : 524288≤b "candidate_vmul_6")
    (written : n≤b "candidate_vadd") :
    ∃ x, StepResult rest b (widthCandidate17 n).surfaceBody "candidate_vadd" n s x
      (fun x => ∀ (i : Coordinate), positionLayout i<n →
        x.mem "candidate_vadd" (positionLayout i) =
      bfCell (FP.add .ieeeValue (bfRead s "candidate_vmul_5" (positionLayout i)) (bfRead s "candidate_vmul_6" (positionLayout i)))) := by
  let result := runCandidate17 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate17 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate17 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i observedInBounds
    exact candidate_add17 rest n s i observedInBounds

theorem launchCandidate17 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 524288≤b "candidate_vmul_5")
    (read1 : 524288≤b "candidate_vmul_6")
    (written : 524288≤b "candidate_vadd") :
    ∃ x, StepResult rest b candidate17.surfaceBody "candidate_vadd" 524288 s x
      (fun x => ∀ (i : Coordinate),
        x.mem "candidate_vadd" (positionLayout i) =
      bfCell (FP.add .ieeeValue (bfRead s "candidate_vmul_5" (positionLayout i)) (bfRead s "candidate_vmul_6" (positionLayout i)))) := by
  rw [← widthCandidate17_exact]
  obtain ⟨x,step⟩ := launchAt rest b 524288 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun i=>step.values i (positionLayout_bound i)⟩

#axiomsClean launchCandidate17
end
end VeriTile.Triton.FP.RopeLayout.Interleave
