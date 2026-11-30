import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair16
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal16 in
theorem executeOriginal16 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original16.surfaceBody "vsub" 12288 s t := by
  let next := runOriginal16 rest 12288 s
  refine ⟨next.val,?_,frameOriginal16 rest 12288 s⟩
  rw [←widthOriginal16_exact]
  exact ⟨next.property,safeOriginal16 rest 12288 s b (fit "vmul_7" 12288 (by decide)) (fit "vmul_8" 12288 (by decide)) (by decide) (fit "vsub" 12288 (by decide))⟩

#axiomsClean executeOriginal16

attribute [local irreducible] runCandidate16 in
theorem executeCandidate16 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate16.surfaceBody "candidate_vsub" 12288 s t := by
  let next := runCandidate16 rest 12288 s
  refine ⟨next.val,?_,frameCandidate16 rest 12288 s⟩
  rw [←widthCandidate16_exact]
  exact ⟨next.property,safeCandidate16 rest 12288 s b (fit "candidate_vmul_5" 12288 (by decide)) (fit "candidate_vmul_6" 12288 (by decide)) (by decide) (fit "candidate_vsub" 12288 (by decide))⟩

#axiomsClean executeCandidate16

attribute [local irreducible] runOriginal16 runCandidate16 in
theorem agree16 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original16.surfaceBody "vsub" 12288 s x)
    (right : WriteStep (model rest) b candidate16.surfaceBody "candidate_vsub" 12288 t y)
    (a14 : Q4 "vmul_7" "candidate_vmul_5" s t)
    (a15 : Q4 "vmul_8" "candidate_vmul_6" s t)
    : Q4 "vsub" "candidate_vsub" x y := by
  let x' := runOriginal16 rest 12288 s
  let y' := runCandidate16 rest 12288 t
  have leftRan : run (model rest) original16.surfaceBody s=some x'.val := by
    rw [←widthOriginal16_exact]
    exact x'.property
  have rightRan : run (model rest) candidate16.surfaceBody t=some y'.val := by
    rw [←widthCandidate16_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired16 rest s t a14 a15

#axiomsClean agree16
end
end VeriTile.Triton.FP.MLARotary.Forward
