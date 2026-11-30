import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair23
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal23 in
theorem executeOriginal23 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original23.surfaceBody "vsub_1" 1024 s t := by
  let next := runOriginal23 rest 1024 s
  refine ⟨next.val,?_,frameOriginal23 rest 1024 s⟩
  rw [←widthOriginal23_exact]
  exact ⟨next.property,safeOriginal23 rest 1024 s b (fit "vmul_11" 1024 (by decide)) (fit "vmul_12" 1024 (by decide)) (by decide) (fit "vsub_1" 1024 (by decide))⟩

#axiomsClean executeOriginal23

attribute [local irreducible] runCandidate24 in
theorem executeCandidate24 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate24.surfaceBody "candidate_vsub_1" 1024 s t := by
  let next := runCandidate24 rest 1024 s
  refine ⟨next.val,?_,frameCandidate24 rest 1024 s⟩
  rw [←widthCandidate24_exact]
  exact ⟨next.property,safeCandidate24 rest 1024 s b (fit "candidate_vmul_9" 1024 (by decide)) (fit "candidate_vmul_10" 1024 (by decide)) (by decide) (fit "candidate_vsub_1" 1024 (by decide))⟩

#axiomsClean executeCandidate24

attribute [local irreducible] runOriginal23 runCandidate24 in
theorem agree23 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original23.surfaceBody "vsub_1" 1024 s x)
    (right : WriteStep (model rest) b candidate24.surfaceBody "candidate_vsub_1" 1024 t y)
    (a21 : K4 "vmul_11" "candidate_vmul_9" s t)
    (a22 : K4 "vmul_12" "candidate_vmul_10" s t)
    : K4 "vsub_1" "candidate_vsub_1" x y := by
  let x' := runOriginal23 rest 1024 s
  let y' := runCandidate24 rest 1024 t
  have leftRan : run (model rest) original23.surfaceBody s=some x'.val := by
    rw [←widthOriginal23_exact]
    exact x'.property
  have rightRan : run (model rest) candidate24.surfaceBody t=some y'.val := by
    rw [←widthCandidate24_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired23 rest s t a21 a22

#axiomsClean agree23
end
end VeriTile.Triton.FP.MLARotary.Forward
