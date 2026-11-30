import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair17
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal17 in
theorem executeOriginal17 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original17.surfaceBody "vneg" 1024 s t := by
  let next := runOriginal17 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameOriginal17 (withBf16Sums rest) 1024 s⟩
  rw [←widthOriginal17_exact]
  exact ⟨next.property,safeOriginal17 (withBf16Sums rest) 1024 s b (fit "vsum_1" 2048 (by decide)) (by decide) (fit "vneg" 1024 (by decide))⟩

#axiomsClean executeOriginal17

attribute [local irreducible] runCandidate17 in
theorem executeCandidate17 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate17.surfaceBody "candidate_vneg" 1024 s t := by
  let next := runCandidate17 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameCandidate17 (withBf16Sums rest) 1024 s⟩
  rw [←widthCandidate17_exact]
  exact ⟨next.property,safeCandidate17 (withBf16Sums rest) 1024 s b (fit "candidate_vsum_1" 2048 (by decide)) (by decide) (fit "candidate_vneg" 1024 (by decide))⟩

#axiomsClean executeCandidate17

attribute [local irreducible] runOriginal17 runCandidate17 in
theorem agree17 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original17.surfaceBody "vneg" 1024 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate17.surfaceBody "candidate_vneg" 1024 t y)
    (read0 : Paired8 "vsum_1" "candidate_vsum_1" s t)
    : Paired4 "vneg" "candidate_vneg" x y := by
  let x' := runOriginal17 (withBf16Sums rest) 1024 s
  let y' := runCandidate17 (withBf16Sums rest) 1024 t
  have leftRan : run (model (withBf16Sums rest)) original17.surfaceBody s=some x'.val := by
    rw [←widthOriginal17_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate17.surfaceBody t=some y'.val := by
    rw [←widthCandidate17_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired17 (withBf16Sums rest) s t read0

#axiomsClean agree17
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
