import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair14
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal14 in
theorem executeOriginal14 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original14.surfaceBody "vsum_1" 2048 s t := by
  let next := runOriginal14 rest 2048 s
  refine ⟨next.val,?_,frameOriginal14 rest 2048 s⟩
  rw [←widthOriginal14_exact]
  exact ⟨next.property,safeOriginal14 rest 2048 s b (fit "input0" 196608 (by decide)) (by decide) (fit "vsum_1" 2048 (by decide))⟩

#axiomsClean executeOriginal14

attribute [local irreducible] runCandidate14 in
theorem executeCandidate14 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate14.surfaceBody "candidate_vsum_1" 2048 s t := by
  let next := runCandidate14 rest 2048 s
  refine ⟨next.val,?_,frameCandidate14 rest 2048 s⟩
  rw [←widthCandidate14_exact]
  exact ⟨next.property,safeCandidate14 rest 2048 s b (fit "input0" 196608 (by decide)) (by decide) (fit "candidate_vsum_1" 2048 (by decide))⟩

#axiomsClean executeCandidate14

attribute [local irreducible] runOriginal14 runCandidate14 in
theorem agree14 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original14.surfaceBody "vsum_1" 2048 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate14.surfaceBody "candidate_vsum_1" 2048 t y)
    (inputs : ∀ j, j<196608 → s.mem "input0" j=t.mem "input0" j)
    : Paired8 "vsum_1" "candidate_vsum_1" x y := by
  let x' := runOriginal14 rest 2048 s
  let y' := runCandidate14 rest 2048 t
  have leftRan : run (model (withBf16Sums rest)) original14.surfaceBody s=some x'.val := by
    rw [←widthOriginal14_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate14.surfaceBody t=some y'.val := by
    rw [←widthCandidate14_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired14 rest s t inputs

#axiomsClean agree14
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
