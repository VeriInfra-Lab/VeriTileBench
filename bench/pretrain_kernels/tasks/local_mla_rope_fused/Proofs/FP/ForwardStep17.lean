import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair17
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal17 in
theorem executeOriginal17 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original17.surfaceBody "vmul_9" 12288 s t := by
  let next := runOriginal17 rest 12288 s
  refine ⟨next.val,?_,frameOriginal17 rest 12288 s⟩
  rw [←widthOriginal17_exact]
  exact ⟨next.property,safeOriginal17 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "vto_copy_5" 1024 (by decide)) (by decide) (fit "vmul_9" 12288 (by decide))⟩

#axiomsClean executeOriginal17

attribute [local irreducible] runCandidate17 in
theorem executeCandidate17 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate17.surfaceBody "candidate_vmul_7" 12288 s t := by
  let next := runCandidate17 rest 12288 s
  refine ⟨next.val,?_,frameCandidate17 rest 12288 s⟩
  rw [←widthCandidate17_exact]
  exact ⟨next.property,safeCandidate17 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fit "candidate_vmul_7" 12288 (by decide))⟩

#axiomsClean executeCandidate17

attribute [local irreducible] runOriginal17 runCandidate17 in
theorem agree17 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original17.surfaceBody "vmul_9" 12288 s x)
    (right : WriteStep (model rest) b candidate17.surfaceBody "candidate_vmul_7" 12288 t y)
    (qInput : SameInput "input0" 73728 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : Q4 "vmul_9" "candidate_vmul_7" x y := by
  let x' := runOriginal17 rest 12288 s
  let y' := runCandidate17 rest 12288 t
  have leftRan : run (model rest) original17.surfaceBody s=some x'.val := by
    rw [←widthOriginal17_exact]
    exact x'.property
  have rightRan : run (model rest) candidate17.surfaceBody t=some y'.val := by
    rw [←widthCandidate17_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired17 rest s t qInput cos

#axiomsClean agree17
end
end VeriTile.Triton.FP.MLARotary.Forward
