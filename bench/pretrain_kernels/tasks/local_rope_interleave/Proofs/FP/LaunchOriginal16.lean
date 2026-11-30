import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.OriginalWord16
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runOriginal16 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤262144) (s : State Word)
    (read0 : 262144≤b "vmul_5")
    (read1 : 262144≤b "vmul_6")
    (written : n≤b "vsub") :
    ∃ x, StepResult rest b (widthOriginal16 n).surfaceBody "vsub" n s x
      (fun x => ∀ (i : HalfCoordinate), inputHalf i<n →
        x.mem "vsub" (inputHalf i) =
      bfCell (FP.sub .ieeeValue (bfRead s "vmul_5" (inputHalf i)) (bfRead s "vmul_6" (inputHalf i)))) := by
  let result := runOriginal16 (tailRest rest) n s
  refine ⟨result.val,?_,frameOriginal16 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeOriginal16 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i observedInBounds
    exact original_sub16 rest n s i observedInBounds

theorem launchOriginal16 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 262144≤b "vmul_5")
    (read1 : 262144≤b "vmul_6")
    (written : 262144≤b "vsub") :
    ∃ x, StepResult rest b original16.surfaceBody "vsub" 262144 s x
      (fun x => ∀ (i : HalfCoordinate),
        x.mem "vsub" (inputHalf i) =
      bfCell (FP.sub .ieeeValue (bfRead s "vmul_5" (inputHalf i)) (bfRead s "vmul_6" (inputHalf i)))) := by
  rw [← widthOriginal16_exact]
  obtain ⟨x,step⟩ := launchAt rest b 262144 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun i=>step.values i (inputHalf_bound i)⟩

#axiomsClean launchOriginal16
end
end VeriTile.Triton.FP.RopeLayout.Interleave
