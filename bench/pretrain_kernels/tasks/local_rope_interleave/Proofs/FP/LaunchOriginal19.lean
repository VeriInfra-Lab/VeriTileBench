import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.OriginalWord19
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runOriginal19 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤262144) (s : State Word)
    (read0 : 262144≤b "vmul_7")
    (read1 : 262144≤b "vmul_8")
    (written : n≤b "vadd") :
    ∃ x, StepResult rest b (widthOriginal19 n).surfaceBody "vadd" n s x
      (fun x => ∀ (i : HalfCoordinate), inputHalf i<n →
        x.mem "vadd" (inputHalf i) =
      bfCell (FP.add .ieeeValue (bfRead s "vmul_7" (inputHalf i)) (bfRead s "vmul_8" (inputHalf i)))) := by
  let result := runOriginal19 (tailRest rest) n s
  refine ⟨result.val,?_,frameOriginal19 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeOriginal19 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i observedInBounds
    exact original_add19 rest n s i observedInBounds

theorem launchOriginal19 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 262144≤b "vmul_7")
    (read1 : 262144≤b "vmul_8")
    (written : 262144≤b "vadd") :
    ∃ x, StepResult rest b original19.surfaceBody "vadd" 262144 s x
      (fun x => ∀ (i : HalfCoordinate),
        x.mem "vadd" (inputHalf i) =
      bfCell (FP.add .ieeeValue (bfRead s "vmul_7" (inputHalf i)) (bfRead s "vmul_8" (inputHalf i)))) := by
  rw [← widthOriginal19_exact]
  obtain ⟨x,step⟩ := launchAt rest b 262144 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun i=>step.values i (inputHalf_bound i)⟩

#axiomsClean launchOriginal19
end
end VeriTile.Triton.FP.RopeLayout.Interleave
