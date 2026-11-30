import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair15
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal15 in
theorem executeOriginal15 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original15.surfaceBody "vmul_15" 1024 s t := by
  let next := runOriginal15 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameOriginal15 (withBf16Sums rest) 1024 s⟩
  rw [←widthOriginal15_exact]
  exact ⟨next.property,safeOriginal15 (withBf16Sums rest) 1024 s b (fit "vsum_1" 2048 (by decide)) (fit "vto_copy_6" 1024 (by decide)) (by decide) (fit "vmul_15" 1024 (by decide))⟩

#axiomsClean executeOriginal15

attribute [local irreducible] runCandidate15 in
theorem executeCandidate15 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate15.surfaceBody "candidate_vmul_13" 1024 s t := by
  let next := runCandidate15 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameCandidate15 (withBf16Sums rest) 1024 s⟩
  rw [←widthCandidate15_exact]
  exact ⟨next.property,safeCandidate15 (withBf16Sums rest) 1024 s b (fit "candidate_vsum_1" 2048 (by decide)) (fit "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fit "candidate_vmul_13" 1024 (by decide))⟩

#axiomsClean executeCandidate15

attribute [local irreducible] runOriginal15 runCandidate15 in
theorem agree15 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original15.surfaceBody "vmul_15" 1024 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate15.surfaceBody "candidate_vmul_13" 1024 t y)
    (inputs : Paired8 "vsum_1" "candidate_vsum_1" s t)
    (sin : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : Paired4 "vmul_15" "candidate_vmul_13" x y := by
  let x' := runOriginal15 (withBf16Sums rest) 1024 s
  let y' := runCandidate15 (withBf16Sums rest) 1024 t
  have leftRan : run (model (withBf16Sums rest)) original15.surfaceBody s=some x'.val := by
    rw [←widthOriginal15_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate15.surfaceBody t=some y'.val := by
    rw [←widthCandidate15_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired15 (withBf16Sums rest) s t inputs sin

#axiomsClean agree15
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
