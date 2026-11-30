import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair20
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal20 in
theorem executeOriginal20 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original20.surfaceBody "vmul_18" 1024 s t := by
  let next := runOriginal20 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameOriginal20 (withBf16Sums rest) 1024 s⟩
  rw [←widthOriginal20_exact]
  exact ⟨next.property,safeOriginal20 (withBf16Sums rest) 1024 s b (fit "vsum_1" 2048 (by decide)) (fit "vto_copy_5" 1024 (by decide)) (by decide) (fit "vmul_18" 1024 (by decide))⟩

#axiomsClean executeOriginal20

attribute [local irreducible] runCandidate20 in
theorem executeCandidate20 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate20.surfaceBody "candidate_vmul_16" 1024 s t := by
  let next := runCandidate20 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameCandidate20 (withBf16Sums rest) 1024 s⟩
  rw [←widthCandidate20_exact]
  exact ⟨next.property,safeCandidate20 (withBf16Sums rest) 1024 s b (fit "candidate_vsum_1" 2048 (by decide)) (fit "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fit "candidate_vmul_16" 1024 (by decide))⟩

#axiomsClean executeCandidate20

attribute [local irreducible] runOriginal20 runCandidate20 in
theorem agree20 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original20.surfaceBody "vmul_18" 1024 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate20.surfaceBody "candidate_vmul_16" 1024 t y)
    (read0 : Paired8 "vsum_1" "candidate_vsum_1" s t)
    (read1 : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : Paired4 "vmul_18" "candidate_vmul_16" x y := by
  let x' := runOriginal20 (withBf16Sums rest) 1024 s
  let y' := runCandidate20 (withBf16Sums rest) 1024 t
  have leftRan : run (model (withBf16Sums rest)) original20.surfaceBody s=some x'.val := by
    rw [←widthOriginal20_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate20.surfaceBody t=some y'.val := by
    rw [←widthCandidate20_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired20 (withBf16Sums rest) s t read0 read1

#axiomsClean agree20
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
