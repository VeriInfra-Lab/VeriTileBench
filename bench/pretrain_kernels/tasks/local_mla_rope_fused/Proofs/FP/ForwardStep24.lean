import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair24
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal24 in
theorem executeOriginal24 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original24.surfaceBody "vmul_13" 1024 s t := by
  let next := runOriginal24 rest 1024 s
  refine ⟨next.val,?_,frameOriginal24 rest 1024 s⟩
  rw [←widthOriginal24_exact]
  exact ⟨next.property,safeOriginal24 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "vto_copy_5" 1024 (by decide)) (by decide) (fit "vmul_13" 1024 (by decide))⟩

#axiomsClean executeOriginal24

attribute [local irreducible] runCandidate25 in
theorem executeCandidate25 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate25.surfaceBody "candidate_vmul_11" 1024 s t := by
  let next := runCandidate25 rest 1024 s
  refine ⟨next.val,?_,frameCandidate25 rest 1024 s⟩
  rw [←widthCandidate25_exact]
  exact ⟨next.property,safeCandidate25 rest 1024 s b (fit "input2" 2048 (by decide)) (fit "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fit "candidate_vmul_11" 1024 (by decide))⟩

#axiomsClean executeCandidate25

attribute [local irreducible] runOriginal24 runCandidate25 in
theorem agree24 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original24.surfaceBody "vmul_13" 1024 s x)
    (right : WriteStep (model rest) b candidate25.surfaceBody "candidate_vmul_11" 1024 t y)
    (kInput : SameInput "input2" 2048 s t)
    (cos : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : K4 "vmul_13" "candidate_vmul_11" x y := by
  let x' := runOriginal24 rest 1024 s
  let y' := runCandidate25 rest 1024 t
  have leftRan : run (model rest) original24.surfaceBody s=some x'.val := by
    rw [←widthOriginal24_exact]
    exact x'.property
  have rightRan : run (model rest) candidate25.surfaceBody t=some y'.val := by
    rw [←widthCandidate25_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired24 rest s t kInput cos

#axiomsClean agree24
end
end VeriTile.Triton.FP.MLARotary.Forward
