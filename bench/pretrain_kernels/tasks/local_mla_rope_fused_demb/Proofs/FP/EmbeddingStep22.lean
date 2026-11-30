import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair22
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal22 in
theorem executeOriginal22 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original22.surfaceBody "vslice_backward" 2048 s t := by
  let next := runOriginal22 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameOriginal22 (withBf16Sums rest) 2048 s⟩
  rw [←widthOriginal22_exact]
  exact ⟨next.property,safeOriginal22 (withBf16Sums rest) 2048 s b (fit "vadd_2" 1024 (by decide)) (by decide) (fit "vslice_backward" 2048 (by decide))⟩

#axiomsClean executeOriginal22

attribute [local irreducible] runCandidate22 in
theorem executeCandidate22 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate22.surfaceBody "candidate_vslice_backward" 2048 s t := by
  let next := runCandidate22 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameCandidate22 (withBf16Sums rest) 2048 s⟩
  rw [←widthCandidate22_exact]
  exact ⟨next.property,safeCandidate22 (withBf16Sums rest) 2048 s b (fit "candidate_vadd_2" 1024 (by decide)) (by decide) (fit "candidate_vslice_backward" 2048 (by decide))⟩

#axiomsClean executeCandidate22

attribute [local irreducible] runOriginal22 runCandidate22 in
theorem agree22 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original22.surfaceBody "vslice_backward" 2048 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate22.surfaceBody "candidate_vslice_backward" 2048 t y)
    (read0 : Paired4 "vadd_2" "candidate_vadd_2" s t)
    : Paired8 "vslice_backward" "candidate_vslice_backward" x y := by
  let x' := runOriginal22 (withBf16Sums rest) 2048 s
  let y' := runCandidate22 (withBf16Sums rest) 2048 t
  have leftRan : run (model (withBf16Sums rest)) original22.surfaceBody s=some x'.val := by
    rw [←widthOriginal22_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate22.surfaceBody t=some y'.val := by
    rw [←widthCandidate22_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired22 (withBf16Sums rest) s t read0

#axiomsClean agree22
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
