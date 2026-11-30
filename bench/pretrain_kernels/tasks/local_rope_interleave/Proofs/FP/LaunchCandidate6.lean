import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.PermutationPrefix
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate6 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤128) (s : State Word)
    (written : n≤b "candidate_vcat") :
    ∃ x, StepResult rest b (widthCandidate6 n).surfaceBody "candidate_vcat" n s x
      (fun x => ∀ (j : Fin n),
        (x.mem "candidate_vcat" j.val).read .int =
      (permutation j.val : Int)) := by
  let result := runCandidate6 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate6 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate6 (tailRest rest) n s b  fits written⟩
  · intro j
    exact permutation_at rest n s j fits

theorem launchCandidate6 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (written : 128≤b "candidate_vcat") :
    ∃ x, StepResult rest b candidate6.surfaceBody "candidate_vcat" 128 s x
      (fun x => ∀ (j : Fin 128),
        (x.mem "candidate_vcat" j.val).read .int =
      (permutation j.val : Int)) := by
  rw [← widthCandidate6_exact]
  obtain ⟨x,step⟩ := launchAt rest b 128 (Nat.le_refl _) s  written
  exact ⟨x,step.trace,step.frame,fun j=>step.values j⟩

#axiomsClean launchCandidate6
end
end VeriTile.Triton.FP.RopeLayout.Interleave
