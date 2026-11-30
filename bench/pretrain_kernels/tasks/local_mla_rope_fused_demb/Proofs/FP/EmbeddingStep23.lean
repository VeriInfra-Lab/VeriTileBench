import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair23
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal23 in
theorem executeOriginal23 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original23.surfaceBody "vslice_backward_1" 2048 s t := by
  let next := runOriginal23 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameOriginal23 (withBf16Sums rest) 2048 s⟩
  rw [←widthOriginal23_exact]
  exact ⟨next.property,safeOriginal23 (withBf16Sums rest) 2048 s b (fit "vadd_3" 1024 (by decide)) (by decide) (fit "vslice_backward_1" 2048 (by decide))⟩

#axiomsClean executeOriginal23

attribute [local irreducible] runCandidate23 in
theorem executeCandidate23 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate23.surfaceBody "candidate_vslice_backward_1" 2048 s t := by
  let next := runCandidate23 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameCandidate23 (withBf16Sums rest) 2048 s⟩
  rw [←widthCandidate23_exact]
  exact ⟨next.property,safeCandidate23 (withBf16Sums rest) 2048 s b (fit "candidate_vadd_3" 1024 (by decide)) (by decide) (fit "candidate_vslice_backward_1" 2048 (by decide))⟩

#axiomsClean executeCandidate23

attribute [local irreducible] runOriginal23 runCandidate23 in
theorem agree23 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original23.surfaceBody "vslice_backward_1" 2048 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate23.surfaceBody "candidate_vslice_backward_1" 2048 t y)
    (read0 : Paired4 "vadd_3" "candidate_vadd_3" s t)
    : Paired8 "vslice_backward_1" "candidate_vslice_backward_1" x y := by
  let x' := runOriginal23 (withBf16Sums rest) 2048 s
  let y' := runCandidate23 (withBf16Sums rest) 2048 t
  have leftRan : run (model (withBf16Sums rest)) original23.surfaceBody s=some x'.val := by
    rw [←widthOriginal23_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate23.surfaceBody t=some y'.val := by
    rw [←widthCandidate23_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired23 (withBf16Sums rest) s t read0

#axiomsClean agree23
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
