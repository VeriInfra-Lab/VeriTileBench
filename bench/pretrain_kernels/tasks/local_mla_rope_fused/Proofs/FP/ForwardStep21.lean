import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair21
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal21 in
theorem executeOriginal21 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original21.surfaceBody "vmul_11" 1024 s t := by
  let next := runOriginal21 rest 1024 s
  refine ⟨next.val,?_,frameOriginal21 rest 1024 s⟩
  rw [←widthOriginal21_exact]
  exact ⟨next.property,safeOriginal21 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "vto_copy_5" 1024 (by decide)) (by decide) (fit "vmul_11" 1024 (by decide))⟩

#axiomsClean executeOriginal21

attribute [local irreducible] runCandidate22 in
theorem executeCandidate22 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate22.surfaceBody "candidate_vmul_9" 1024 s t := by
  let next := runCandidate22 rest 1024 s
  refine ⟨next.val,?_,frameCandidate22 rest 1024 s⟩
  rw [←widthCandidate22_exact]
  exact ⟨next.property,safeCandidate22 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fit "candidate_vmul_9" 1024 (by decide))⟩

#axiomsClean executeCandidate22

attribute [local irreducible] runOriginal21 runCandidate22 in
theorem agree21 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original21.surfaceBody "vmul_11" 1024 s x)
    (right : WriteStep (model rest) b candidate22.surfaceBody "candidate_vmul_9" 1024 t y)
    (kInput : SameInput "input2" 2048 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : K4 "vmul_11" "candidate_vmul_9" x y := by
  let x' := runOriginal21 rest 1024 s
  let y' := runCandidate22 rest 1024 t
  have leftRan : run (model rest) original21.surfaceBody s=some x'.val := by
    rw [←widthOriginal21_exact]
    exact x'.property
  have rightRan : run (model rest) candidate22.surfaceBody t=some y'.val := by
    rw [←widthCandidate22_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired21 rest s t kInput cos

#axiomsClean agree21
end
end VeriTile.Triton.FP.MLARotary.Forward
