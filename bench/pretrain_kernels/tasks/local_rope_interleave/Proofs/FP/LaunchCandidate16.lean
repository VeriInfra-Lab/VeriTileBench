import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.CandidateStack
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate16 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤524288) (s : State Word)
    (read0 : 524288≤b "candidate_vstack")
    (read1 : 16384≤b "candidate_vto_copy_3")
    (written : n≤b "candidate_vmul_6") :
    ∃ x, StepResult rest b (widthCandidate16 n).surfaceBody "candidate_vmul_6" n s x
      (fun x => ∀ (i : Coordinate), positionLayout i<n →
        x.mem "candidate_vmul_6" (positionLayout i) =
      bfCell (FP.mul .ieeeValue (bfRead s "candidate_vstack" (positionLayout i))
        (bfRead s "candidate_vto_copy_3" (phaseIndex i)))) := by
  let result := runCandidate16 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate16 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate16 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i observedInBounds
    exact candidate_sine16 rest n s i observedInBounds

theorem launchCandidate16 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 524288≤b "candidate_vstack")
    (read1 : 16384≤b "candidate_vto_copy_3")
    (written : 524288≤b "candidate_vmul_6") :
    ∃ x, StepResult rest b candidate16.surfaceBody "candidate_vmul_6" 524288 s x
      (fun x => ∀ (i : Coordinate),
        x.mem "candidate_vmul_6" (positionLayout i) =
      bfCell (FP.mul .ieeeValue (bfRead s "candidate_vstack" (positionLayout i))
        (bfRead s "candidate_vto_copy_3" (phaseIndex i)))) := by
  rw [← widthCandidate16_exact]
  obtain ⟨x,step⟩ := launchAt rest b 524288 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun i=>step.values i (positionLayout_bound i)⟩

#axiomsClean launchCandidate16
end
end VeriTile.Triton.FP.RopeLayout.Interleave
