import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair22
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal22 in
theorem executeOriginal22 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original22.surfaceBody "vmul_12" 1024 s t := by
  let next := runOriginal22 rest 1024 s
  refine ⟨next.val,?_,frameOriginal22 rest 1024 s⟩
  rw [←widthOriginal22_exact]
  exact ⟨next.property,safeOriginal22 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "vto_copy_6" 1024 (by decide)) (by decide) (fit "vmul_12" 1024 (by decide))⟩

#axiomsClean executeOriginal22

attribute [local irreducible] runCandidate23 in
theorem executeCandidate23 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate23.surfaceBody "candidate_vmul_10" 1024 s t := by
  let next := runCandidate23 rest 1024 s
  refine ⟨next.val,?_,frameCandidate23 rest 1024 s⟩
  rw [←widthCandidate23_exact]
  exact ⟨next.property,safeCandidate23 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fit "candidate_vmul_10" 1024 (by decide))⟩

#axiomsClean executeCandidate23

attribute [local irreducible] runOriginal22 runCandidate23 in
theorem agree22 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original22.surfaceBody "vmul_12" 1024 s x)
    (right : WriteStep (model rest) b candidate23.surfaceBody "candidate_vmul_10" 1024 t y)
    (kInput : SameInput "input2" 2048 s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : K4 "vmul_12" "candidate_vmul_10" x y := by
  let x' := runOriginal22 rest 1024 s
  let y' := runCandidate23 rest 1024 t
  have leftRan : run (model rest) original22.surfaceBody s=some x'.val := by
    rw [←widthOriginal22_exact]
    exact x'.property
  have rightRan : run (model rest) candidate23.surfaceBody t=some y'.val := by
    rw [←widthCandidate23_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired22 rest s t kInput sin

#axiomsClean agree22
end
end VeriTile.Triton.FP.MLARotary.Forward
