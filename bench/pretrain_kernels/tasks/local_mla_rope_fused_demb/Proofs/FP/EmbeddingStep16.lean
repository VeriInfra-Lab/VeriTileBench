import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair16
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal16 in
theorem executeOriginal16 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original16.surfaceBody "vmul_16" 1024 s t := by
  let next := runOriginal16 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameOriginal16 (withBf16Sums rest) 1024 s⟩
  rw [←widthOriginal16_exact]
  exact ⟨next.property,safeOriginal16 (withBf16Sums rest) 1024 s b (fit "vsum_1" 2048 (by decide)) (fit "vto_copy_5" 1024 (by decide)) (by decide) (fit "vmul_16" 1024 (by decide))⟩

#axiomsClean executeOriginal16

attribute [local irreducible] runCandidate16 in
theorem executeCandidate16 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate16.surfaceBody "candidate_vmul_14" 1024 s t := by
  let next := runCandidate16 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameCandidate16 (withBf16Sums rest) 1024 s⟩
  rw [←widthCandidate16_exact]
  exact ⟨next.property,safeCandidate16 (withBf16Sums rest) 1024 s b (fit "candidate_vsum_1" 2048 (by decide)) (fit "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fit "candidate_vmul_14" 1024 (by decide))⟩

#axiomsClean executeCandidate16

attribute [local irreducible] runOriginal16 runCandidate16 in
theorem agree16 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original16.surfaceBody "vmul_16" 1024 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate16.surfaceBody "candidate_vmul_14" 1024 t y)
    (read0 : Paired8 "vsum_1" "candidate_vsum_1" s t)
    (read1 : Coefficients "vto_copy_5" "candidate_vto_copy_1" s t)
    : Paired4 "vmul_16" "candidate_vmul_14" x y := by
  let x' := runOriginal16 (withBf16Sums rest) 1024 s
  let y' := runCandidate16 (withBf16Sums rest) 1024 t
  have leftRan : run (model (withBf16Sums rest)) original16.surfaceBody s=some x'.val := by
    rw [←widthOriginal16_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate16.surfaceBody t=some y'.val := by
    rw [←widthCandidate16_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired16 (withBf16Sums rest) s t read0 read1

#axiomsClean agree16
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
