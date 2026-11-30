import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair25
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal25 in
theorem executeOriginal25 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original25.surfaceBody "vmul_14" 1024 s t := by
  let next := runOriginal25 rest 1024 s
  refine ⟨next.val,?_,frameOriginal25 rest 1024 s⟩
  rw [←widthOriginal25_exact]
  exact ⟨next.property,safeOriginal25 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "vto_copy_6" 1024 (by decide)) (by decide) (fit "vmul_14" 1024 (by decide))⟩

#axiomsClean executeOriginal25

attribute [local irreducible] runCandidate26 in
theorem executeCandidate26 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate26.surfaceBody "candidate_vmul_12" 1024 s t := by
  let next := runCandidate26 rest 1024 s
  refine ⟨next.val,?_,frameCandidate26 rest 1024 s⟩
  rw [←widthCandidate26_exact]
  exact ⟨next.property,safeCandidate26 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fit "candidate_vmul_12" 1024 (by decide))⟩

#axiomsClean executeCandidate26

attribute [local irreducible] runOriginal25 runCandidate26 in
theorem agree25 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original25.surfaceBody "vmul_14" 1024 s x)
    (right : WriteStep (model rest) b candidate26.surfaceBody "candidate_vmul_12" 1024 t y)
    (kInput : SameInput "input2" 2048 s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : K4 "vmul_14" "candidate_vmul_12" x y := by
  let x' := runOriginal25 rest 1024 s
  let y' := runCandidate26 rest 1024 t
  have leftRan : run (model rest) original25.surfaceBody s=some x'.val := by
    rw [←widthOriginal25_exact]
    exact x'.property
  have rightRan : run (model rest) candidate26.surfaceBody t=some y'.val := by
    rw [←widthCandidate26_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired25 rest s t kInput sin

#axiomsClean agree25
end
end VeriTile.Triton.FP.MLARotary.Forward
