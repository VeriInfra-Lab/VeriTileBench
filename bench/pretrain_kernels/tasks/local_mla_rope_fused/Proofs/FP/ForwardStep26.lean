import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair26
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal26 in
theorem executeOriginal26 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original26.surfaceBody "vadd_1" 1024 s t := by
  let next := runOriginal26 rest 1024 s
  refine ⟨next.val,?_,frameOriginal26 rest 1024 s⟩
  rw [←widthOriginal26_exact]
  exact ⟨next.property,safeOriginal26 rest 1024 s b (fit "vmul_13" 1024 (by decide)) (fit "vmul_14" 1024 (by decide)) (by decide) (fit "vadd_1" 1024 (by decide))⟩

#axiomsClean executeOriginal26

attribute [local irreducible] runCandidate27 in
theorem executeCandidate27 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate27.surfaceBody "candidate_vadd_1" 1024 s t := by
  let next := runCandidate27 rest 1024 s
  refine ⟨next.val,?_,frameCandidate27 rest 1024 s⟩
  rw [←widthCandidate27_exact]
  exact ⟨next.property,safeCandidate27 rest 1024 s b (fit "candidate_vmul_11" 1024 (by decide)) (fit "candidate_vmul_12" 1024 (by decide)) (by decide) (fit "candidate_vadd_1" 1024 (by decide))⟩

#axiomsClean executeCandidate27

attribute [local irreducible] runOriginal26 runCandidate27 in
theorem agree26 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original26.surfaceBody "vadd_1" 1024 s x)
    (right : WriteStep (model rest) b candidate27.surfaceBody "candidate_vadd_1" 1024 t y)
    (a24 : K4 "vmul_13" "candidate_vmul_11" s t)
    (a25 : K4 "vmul_14" "candidate_vmul_12" s t)
    : K4 "vadd_1" "candidate_vadd_1" x y := by
  let x' := runOriginal26 rest 1024 s
  let y' := runCandidate27 rest 1024 t
  have leftRan : run (model rest) original26.surfaceBody s=some x'.val := by
    rw [←widthOriginal26_exact]
    exact x'.property
  have rightRan : run (model rest) candidate27.surfaceBody t=some y'.val := by
    rw [←widthCandidate27_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired26 rest s t a24 a25

#axiomsClean agree26
end
end VeriTile.Triton.FP.MLARotary.Forward
