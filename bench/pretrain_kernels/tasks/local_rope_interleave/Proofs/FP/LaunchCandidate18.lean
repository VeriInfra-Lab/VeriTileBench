import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Copies
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runCandidate18 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤524288) (s : State Word)
    (read0 : 524288≤b "candidate_vadd")
    (read1 : 524288≤b "input0")
    (written : n≤b "candidate_vcat_1") :
    ∃ x, StepResult rest b (widthCandidate18 n).surfaceBody "candidate_vcat_1" n s x
      (fun x => ∀ (j : Fin n),
        x.mem "candidate_vcat_1" j.val =
      Cell.mk .bf16 ((s.mem "candidate_vadd" j.val).read .bf16)) := by
  let result := runCandidate18 (tailRest rest) n s
  refine ⟨result.val,?_,frameCandidate18 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeCandidate18 (tailRest rest) n s b read0 read1 fits written⟩
  · intro j
    exact candidate_concat18 rest n s j fits

theorem launchCandidate18 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 524288≤b "candidate_vadd")
    (read1 : 524288≤b "input0")
    (written : 524288≤b "candidate_vcat_1") :
    ∃ x, StepResult rest b candidate18.surfaceBody "candidate_vcat_1" 524288 s x
      (fun x => ∀ (j : Fin 524288),
        x.mem "candidate_vcat_1" j.val =
      Cell.mk .bf16 ((s.mem "candidate_vadd" j.val).read .bf16)) := by
  rw [← widthCandidate18_exact]
  obtain ⟨x,step⟩ := launchAt rest b 524288 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun j=>step.values j⟩

#axiomsClean launchCandidate18
end
end VeriTile.Triton.FP.RopeLayout.Interleave
