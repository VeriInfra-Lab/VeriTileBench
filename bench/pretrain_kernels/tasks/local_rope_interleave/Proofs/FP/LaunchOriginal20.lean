import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.PermutationPrefix
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runOriginal20 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤524288) (s : State Word)
    (read0 : 262144≤b "vsub")
    (read1 : 262144≤b "vadd")
    (written : n≤b "vcat_2") :
    ∃ x, StepResult rest b (widthOriginal20 n).surfaceBody "vcat_2" n s x
      (fun x => ∀ (i : HalfCoordinate) (high : Bool), inputLayout (outputLane i high)<n →
        x.mem "vcat_2" (inputLayout (outputLane i high)) =
      Cell.mk .bf16 ((s.mem (if high then "vadd" else "vsub") (inputHalf i)).read .bf16)) := by
  let result := runOriginal20 (tailRest rest) n s
  refine ⟨result.val,?_,frameOriginal20 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeOriginal20 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i high observedInBounds
    exact original_concat20 rest n s i high observedInBounds

theorem launchOriginal20 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 262144≤b "vsub")
    (read1 : 262144≤b "vadd")
    (written : 524288≤b "vcat_2") :
    ∃ x, StepResult rest b original20.surfaceBody "vcat_2" 524288 s x
      (fun x => ∀ (i : HalfCoordinate) (high : Bool),
        x.mem "vcat_2" (inputLayout (outputLane i high)) =
      Cell.mk .bf16 ((s.mem (if high then "vadd" else "vsub") (inputHalf i)).read .bf16)) := by
  rw [← widthOriginal20_exact]
  obtain ⟨x,step⟩ := launchAt rest b 524288 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun i high=>step.values i high (inputLayout_bound (outputLane i high))⟩

#axiomsClean launchOriginal20
end
end VeriTile.Triton.FP.RopeLayout.Interleave
