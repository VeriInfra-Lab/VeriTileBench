import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair14
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal14 in
theorem executeOriginal14 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original14.surfaceBody "vmul_7" 12288 s t := by
  let next := runOriginal14 rest 12288 s
  refine ⟨next.val,?_,frameOriginal14 rest 12288 s⟩
  rw [←widthOriginal14_exact]
  exact ⟨next.property,safeOriginal14 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "vto_copy_5" 1024 (by decide)) (by decide) (fit "vmul_7" 12288 (by decide))⟩

#axiomsClean executeOriginal14

attribute [local irreducible] runCandidate14 in
theorem executeCandidate14 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate14.surfaceBody "candidate_vmul_5" 12288 s t := by
  let next := runCandidate14 rest 12288 s
  refine ⟨next.val,?_,frameCandidate14 rest 12288 s⟩
  rw [←widthCandidate14_exact]
  exact ⟨next.property,safeCandidate14 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fit "candidate_vmul_5" 12288 (by decide))⟩

#axiomsClean executeCandidate14

attribute [local irreducible] runOriginal14 runCandidate14 in
theorem agree14 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original14.surfaceBody "vmul_7" 12288 s x)
    (right : WriteStep (model rest) b candidate14.surfaceBody "candidate_vmul_5" 12288 t y)
    (qInput : SameInput "input0" 73728 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : Q4 "vmul_7" "candidate_vmul_5" x y := by
  let x' := runOriginal14 rest 12288 s
  let y' := runCandidate14 rest 12288 t
  have leftRan : run (model rest) original14.surfaceBody s=some x'.val := by
    rw [←widthOriginal14_exact]
    exact x'.property
  have rightRan : run (model rest) candidate14.surfaceBody t=some y'.val := by
    rw [←widthCandidate14_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired14 rest s t qInput cos

#axiomsClean agree14
end
end VeriTile.Triton.FP.MLARotary.Forward
