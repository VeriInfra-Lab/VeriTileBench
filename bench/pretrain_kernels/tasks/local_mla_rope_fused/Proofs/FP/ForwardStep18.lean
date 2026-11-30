import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair18
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal18 in
theorem executeOriginal18 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original18.surfaceBody "vmul_10" 12288 s t := by
  let next := runOriginal18 rest 12288 s
  refine ⟨next.val,?_,frameOriginal18 rest 12288 s⟩
  rw [←widthOriginal18_exact]
  exact ⟨next.property,safeOriginal18 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "vto_copy_6" 1024 (by decide)) (by decide) (fit "vmul_10" 12288 (by decide))⟩

#axiomsClean executeOriginal18

attribute [local irreducible] runCandidate18 in
theorem executeCandidate18 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate18.surfaceBody "candidate_vmul_8" 12288 s t := by
  let next := runCandidate18 rest 12288 s
  refine ⟨next.val,?_,frameCandidate18 rest 12288 s⟩
  rw [←widthCandidate18_exact]
  exact ⟨next.property,safeCandidate18 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fit "candidate_vmul_8" 12288 (by decide))⟩

#axiomsClean executeCandidate18

attribute [local irreducible] runOriginal18 runCandidate18 in
theorem agree18 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original18.surfaceBody "vmul_10" 12288 s x)
    (right : WriteStep (model rest) b candidate18.surfaceBody "candidate_vmul_8" 12288 t y)
    (qInput : SameInput "input0" 73728 s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : Q4 "vmul_10" "candidate_vmul_8" x y := by
  let x' := runOriginal18 rest 12288 s
  let y' := runCandidate18 rest 12288 t
  have leftRan : run (model rest) original18.surfaceBody s=some x'.val := by
    rw [←widthOriginal18_exact]
    exact x'.property
  have rightRan : run (model rest) candidate18.surfaceBody t=some y'.val := by
    rw [←widthCandidate18_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired18 rest s t qInput sin

#axiomsClean agree18
end
end VeriTile.Triton.FP.MLARotary.Forward
