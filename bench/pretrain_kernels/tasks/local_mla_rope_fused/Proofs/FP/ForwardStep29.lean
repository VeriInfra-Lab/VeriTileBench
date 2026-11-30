import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair29
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal29 in
theorem executeOriginal29 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original29.surfaceBody "vcat_6" 73728 s t := by
  let next := runOriginal29 rest 73728 s
  refine ⟨next.val,?_,frameOriginal29 rest 73728 s⟩
  rw [←widthOriginal29_exact]
  exact ⟨next.property,safeOriginal29 rest 73728 s b (fit "input1" 98304 (by decide)) (fit "vcat_4" 2048 (by decide)) (by decide) (fit "vcat_6" 73728 (by decide))⟩

#axiomsClean executeOriginal29

attribute [local irreducible] runCandidate29 in
theorem executeCandidate29 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate29.surfaceBody "candidate_vcat_5" 73728 s t := by
  let next := runCandidate29 rest 73728 s
  refine ⟨next.val,?_,frameCandidate29 rest 73728 s⟩
  rw [←widthCandidate29_exact]
  exact ⟨next.property,safeCandidate29 rest 73728 s b (fit "input1" 98304 (by decide)) (fit "candidate_vcat_4" 2048 (by decide)) (by decide) (fit "candidate_vcat_5" 73728 (by decide))⟩

#axiomsClean executeCandidate29

attribute [local irreducible] runOriginal29 runCandidate29 in
theorem agree29 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original29.surfaceBody "vcat_6" 73728 s x)
    (right : WriteStep (model rest) b candidate29.surfaceBody "candidate_vcat_5" 73728 t y)
    (keyResidual : SameInput "input1" 98304 s t)
    (a27 : K8 "vcat_4" "candidate_vcat_4" s t)
    : Q24 "vcat_6" "candidate_vcat_5" x y := by
  let x' := runOriginal29 rest 73728 s
  let y' := runCandidate29 rest 73728 t
  have leftRan : run (model rest) original29.surfaceBody s=some x'.val := by
    rw [←widthOriginal29_exact]
    exact x'.property
  have rightRan : run (model rest) candidate29.surfaceBody t=some y'.val := by
    rw [←widthCandidate29_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired29 rest s t keyResidual a27

#axiomsClean agree29
end
end VeriTile.Triton.FP.MLARotary.Forward
