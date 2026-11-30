import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Proofs.FP.ForwardPair20
namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal20 in
theorem executeOriginal20 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b original20.surfaceBody "vcat_3" 24576 s t := by
  let next := runOriginal20 rest 24576 s
  refine ⟨next.val,?_,frameOriginal20 rest 24576 s⟩
  rw [←widthOriginal20_exact]
  exact ⟨next.property,safeOriginal20 rest 24576 s b (fit "vsub" 12288 (by decide)) (fit "vadd" 12288 (by decide)) (by decide) (fit "vcat_3" 24576 (by decide))⟩

#axiomsClean executeOriginal20

attribute [local irreducible] runCandidate20 in
theorem executeCandidate20 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model rest) b candidate20.surfaceBody "candidate_vcat_2" 24576 s t := by
  let next := runCandidate20 rest 24576 s
  refine ⟨next.val,?_,frameCandidate20 rest 24576 s⟩
  rw [←widthCandidate20_exact]
  exact ⟨next.property,safeCandidate20 rest 24576 s b (fit "candidate_vsub" 12288 (by decide)) (fit "candidate_vadd" 12288 (by decide)) (by decide) (fit "candidate_vcat_2" 24576 (by decide))⟩

#axiomsClean executeCandidate20

attribute [local irreducible] runOriginal20 runCandidate20 in
theorem agree20 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model rest) b original20.surfaceBody "vcat_3" 24576 s x)
    (right : WriteStep (model rest) b candidate20.surfaceBody "candidate_vcat_2" 24576 t y)
    (a16 : Q4 "vsub" "candidate_vsub" s t)
    (a19 : Q4 "vadd" "candidate_vadd" s t)
    : Q8 "vcat_3" "candidate_vcat_2" x y := by
  let x' := runOriginal20 rest 24576 s
  let y' := runCandidate20 rest 24576 t
  have leftRan : run (model rest) original20.surfaceBody s=some x'.val := by
    rw [←widthOriginal20_exact]
    exact x'.property
  have rightRan : run (model rest) candidate20.surfaceBody t=some y'.val := by
    rw [←widthCandidate20_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired20 rest s t a16 a19

#axiomsClean agree20
end
end VeriTile.Triton.FP.MLARotary.Forward
