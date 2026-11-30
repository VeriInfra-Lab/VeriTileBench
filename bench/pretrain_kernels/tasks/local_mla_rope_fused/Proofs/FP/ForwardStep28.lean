import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair28
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal28 in
theorem executeOriginal28 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original28.surfaceBody "vcat_5" 73728 s t := by
  let next := runOriginal28 rest 73728 s
  refine ⟨next.val,?_,frameOriginal28 rest 73728 s⟩
  rw [←widthOriginal28_exact]
  exact ⟨next.property,safeOriginal28 rest 73728 s b (fit "input0" 73728 (by decide)) (fit "vcat_3" 24576 (by decide)) (by decide) (fit "vcat_5" 73728 (by decide))⟩

#axiomsClean executeOriginal28

attribute [local irreducible] runCandidate21 in
theorem executeCandidate21 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate21.surfaceBody "candidate_vcat_3" 73728 s t := by
  let next := runCandidate21 rest 73728 s
  refine ⟨next.val,?_,frameCandidate21 rest 73728 s⟩
  rw [←widthCandidate21_exact]
  exact ⟨next.property,safeCandidate21 rest 73728 s b (fit "input0" 73728 (by decide)) (fit "candidate_vcat_2" 24576 (by decide)) (by decide) (fit "candidate_vcat_3" 73728 (by decide))⟩

#axiomsClean executeCandidate21

attribute [local irreducible] runOriginal28 runCandidate21 in
theorem agree28 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original28.surfaceBody "vcat_5" 73728 s x)
    (right : WriteStep (model rest) b candidate21.surfaceBody "candidate_vcat_3" 73728 t y)
    (qInput : SameInput "input0" 73728 s t)
    (a20 : Q8 "vcat_3" "candidate_vcat_2" s t)
    : Q24 "vcat_5" "candidate_vcat_3" x y := by
  let x' := runOriginal28 rest 73728 s
  let y' := runCandidate21 rest 73728 t
  have leftRan : run (model rest) original28.surfaceBody s=some x'.val := by
    rw [←widthOriginal28_exact]
    exact x'.property
  have rightRan : run (model rest) candidate21.surfaceBody t=some y'.val := by
    rw [←widthCandidate21_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired28 rest s t qInput a20

#axiomsClean agree28
end
end VeriTile.Triton.FP.MLARotary.Forward
