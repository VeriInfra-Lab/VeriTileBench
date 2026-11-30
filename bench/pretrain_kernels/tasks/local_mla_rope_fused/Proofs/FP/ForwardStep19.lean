import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair19
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal19 in
theorem executeOriginal19 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original19.surfaceBody "vadd" 12288 s t := by
  let next := runOriginal19 rest 12288 s
  refine ⟨next.val,?_,frameOriginal19 rest 12288 s⟩
  rw [←widthOriginal19_exact]
  exact ⟨next.property,safeOriginal19 rest 12288 s b (fit "vmul_9" 12288 (by decide)) (fit "vmul_10" 12288 (by decide)) (by decide) (fit "vadd" 12288 (by decide))⟩

#axiomsClean executeOriginal19

attribute [local irreducible] runCandidate19 in
theorem executeCandidate19 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate19.surfaceBody "candidate_vadd" 12288 s t := by
  let next := runCandidate19 rest 12288 s
  refine ⟨next.val,?_,frameCandidate19 rest 12288 s⟩
  rw [←widthCandidate19_exact]
  exact ⟨next.property,safeCandidate19 rest 12288 s b (fit "candidate_vmul_7" 12288 (by decide)) (fit "candidate_vmul_8" 12288 (by decide)) (by decide) (fit "candidate_vadd" 12288 (by decide))⟩

#axiomsClean executeCandidate19

attribute [local irreducible] runOriginal19 runCandidate19 in
theorem agree19 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original19.surfaceBody "vadd" 12288 s x)
    (right : WriteStep (model rest) b candidate19.surfaceBody "candidate_vadd" 12288 t y)
    (a17 : Q4 "vmul_9" "candidate_vmul_7" s t)
    (a18 : Q4 "vmul_10" "candidate_vmul_8" s t)
    : Q4 "vadd" "candidate_vadd" x y := by
  let x' := runOriginal19 rest 12288 s
  let y' := runCandidate19 rest 12288 t
  have leftRan : run (model rest) original19.surfaceBody s=some x'.val := by
    rw [←widthOriginal19_exact]
    exact x'.property
  have rightRan : run (model rest) candidate19.surfaceBody t=some y'.val := by
    rw [←widthCandidate19_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired19 rest s t a17 a18

#axiomsClean agree19
end
end VeriTile.Triton.FP.MLARotary.Forward
