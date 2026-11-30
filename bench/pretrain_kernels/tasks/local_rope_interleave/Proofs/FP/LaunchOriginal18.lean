import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.StepResult
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Word18
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

attribute [local irreducible] runOriginal18 in
private theorem launchAt (rest : Algebra Word) (b : RegionName→Nat) (n : Nat)
    (fits : n≤262144) (s : State Word)
    (read0 : 524288≤b "input0")
    (read1 : 16384≤b "vto_copy_4")
    (written : n≤b "vmul_8") :
    ∃ x, StepResult rest b (widthOriginal18 n).surfaceBody "vmul_8" n s x
      (fun x => ∀ (i : HalfCoordinate), inputHalf i<n →
        x.mem "vmul_8" (inputHalf i) =
      bfCell (FP.mul .ieeeValue (bfRead s "input0" (inputLayout (lane i Bool.false)))
        (bfRead s "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false)))) := by
  let result := runOriginal18 (tailRest rest) n s
  refine ⟨result.val,?_,frameOriginal18 (tailRest rest) n s,?_⟩
  · exact ⟨result.property,safeOriginal18 (tailRest rest) n s b read0 read1 fits written⟩
  · intro i observedInBounds
    exact original_mul18 rest n s i observedInBounds

theorem launchOriginal18 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (read0 : 524288≤b "input0")
    (read1 : 16384≤b "vto_copy_4")
    (written : 262144≤b "vmul_8") :
    ∃ x, StepResult rest b original18.surfaceBody "vmul_8" 262144 s x
      (fun x => ∀ (i : HalfCoordinate),
        x.mem "vmul_8" (inputHalf i) =
      bfCell (FP.mul .ieeeValue (bfRead s "input0" (inputLayout (lane i Bool.false)))
        (bfRead s "vto_copy_4" (oldPhaseAddr i.2.2.1 i.2.2.2 Bool.false)))) := by
  rw [← widthOriginal18_exact]
  obtain ⟨x,step⟩ := launchAt rest b 262144 (Nat.le_refl _) s read0 read1 written
  exact ⟨x,step.trace,step.frame,fun i=>step.values i (inputHalf_bound i)⟩

#axiomsClean launchOriginal18
end
end VeriTile.Triton.FP.RopeLayout.Interleave
