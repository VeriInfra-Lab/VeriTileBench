import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair24
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal24 in
theorem executeOriginal24 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original24.surfaceBody "vadd_4" 2048 s t := by
  let next := runOriginal24 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameOriginal24 (withBf16Sums rest) 2048 s⟩
  rw [←widthOriginal24_exact]
  exact ⟨next.property,safeOriginal24 (withBf16Sums rest) 2048 s b (fit "vslice_backward" 2048 (by decide)) (fit "vslice_backward_1" 2048 (by decide)) (by decide) (fit "vadd_4" 2048 (by decide))⟩

#axiomsClean executeOriginal24

attribute [local irreducible] runCandidate24 in
theorem executeCandidate24 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate24.surfaceBody "candidate_vadd_4" 2048 s t := by
  let next := runCandidate24 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameCandidate24 (withBf16Sums rest) 2048 s⟩
  rw [←widthCandidate24_exact]
  exact ⟨next.property,safeCandidate24 (withBf16Sums rest) 2048 s b (fit "candidate_vslice_backward" 2048 (by decide)) (fit "candidate_vslice_backward_1" 2048 (by decide)) (by decide) (fit "candidate_vadd_4" 2048 (by decide))⟩

#axiomsClean executeCandidate24

attribute [local irreducible] runOriginal24 runCandidate24 in
theorem agree24 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original24.surfaceBody "vadd_4" 2048 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate24.surfaceBody "candidate_vadd_4" 2048 t y)
    (read0 : Paired8 "vslice_backward" "candidate_vslice_backward" s t)
    (read1 : Paired8 "vslice_backward_1" "candidate_vslice_backward_1" s t)
    : Paired8 "vadd_4" "candidate_vadd_4" x y := by
  let x' := runOriginal24 (withBf16Sums rest) 2048 s
  let y' := runCandidate24 (withBf16Sums rest) 2048 t
  have leftRan : run (model (withBf16Sums rest)) original24.surfaceBody s=some x'.val := by
    rw [←widthOriginal24_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate24.surfaceBody t=some y'.val := by
    rw [←widthCandidate24_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired24 (withBf16Sums rest) s t read0 read1

#axiomsClean agree24
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
