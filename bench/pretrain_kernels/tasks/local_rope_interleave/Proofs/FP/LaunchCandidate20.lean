import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Copies
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate20 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤524288) (s : State Word)
    (read0 : 524288≤b "candidate_vindex")
    (written : n≤b "out") :
    ∃ x, StepResult rest b (widthCandidate20 n).surfaceBody "out" n s x
      (fun x => ∀ (j : Fin n),
        x.mem "out" j.val =
      Cell.mk .bf16 ((s.mem "candidate_vindex" j.val).read .bf16)) := by
  let result := runCandidate20 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate20 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate20 (tailRest rest) n s b read0 fits written⟩
  · intro j
    exact candidate_result20 rest n s j fits

theorem launchCandidate20 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 524288≤b "candidate_vindex")
    (written : 524288≤b "out") :
    ∃ x, StepResult rest b candidate20.surfaceBody "out" 524288 s x
      (fun x => ∀ (j : Fin 524288),
        x.mem "out" j.val =
      Cell.mk .bf16 ((s.mem "candidate_vindex" j.val).read .bf16)) := by
  rw [← widthCandidate20_exact]
  obtain ⟨x,step⟩ := launchAt rest b 524288 (Nat.le_refl _) s read0 written
  exact ⟨x,step.trace,step.frame,fun j=>step.values j⟩

#axiomsClean launchCandidate20
end
end VeriTile.Triton.FP.RopeLayout.Interleave
