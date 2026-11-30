import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair15
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal15 in
theorem executeOriginal15 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original15.surfaceBody "vmul_8" 12288 s t := by
  let next := runOriginal15 rest 12288 s
  refine ⟨next.val,?_,frameOriginal15 rest 12288 s⟩
  rw [←widthOriginal15_exact]
  exact ⟨next.property,safeOriginal15 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "vto_copy_6" 1024 (by decide)) (by decide) (fit "vmul_8" 12288 (by decide))⟩

#axiomsClean executeOriginal15

attribute [local irreducible] runCandidate15 in
theorem executeCandidate15 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate15.surfaceBody "candidate_vmul_6" 12288 s t := by
  let next := runCandidate15 rest 12288 s
  refine ⟨next.val,?_,frameCandidate15 rest 12288 s⟩
  rw [←widthCandidate15_exact]
  exact ⟨next.property,safeCandidate15 rest 12288 s b (fit "input0" 73728 (by decide)) (fit "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fit "candidate_vmul_6" 12288 (by decide))⟩

#axiomsClean executeCandidate15

attribute [local irreducible] runOriginal15 runCandidate15 in
theorem agree15 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original15.surfaceBody "vmul_8" 12288 s x)
    (right : WriteStep (model rest) b candidate15.surfaceBody "candidate_vmul_6" 12288 t y)
    (qInput : SameInput "input0" 73728 s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : Q4 "vmul_8" "candidate_vmul_6" x y := by
  let x' := runOriginal15 rest 12288 s
  let y' := runCandidate15 rest 12288 t
  have leftRan : run (model rest) original15.surfaceBody s=some x'.val := by
    rw [←widthOriginal15_exact]
    exact x'.property
  have rightRan : run (model rest) candidate15.surfaceBody t=some y'.val := by
    rw [←widthCandidate15_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired15 rest s t qInput sin

#axiomsClean agree15
end
end VeriTile.Triton.FP.MLARotary.Forward
