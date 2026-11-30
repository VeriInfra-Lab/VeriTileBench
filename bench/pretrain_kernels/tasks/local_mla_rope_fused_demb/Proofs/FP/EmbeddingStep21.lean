import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair21
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal21 in
theorem executeOriginal21 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original21.surfaceBody "vadd_3" 1024 s t := by
  let next := runOriginal21 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameOriginal21 (withBf16Sums rest) 1024 s⟩
  rw [←widthOriginal21_exact]
  exact ⟨next.property,safeOriginal21 (withBf16Sums rest) 1024 s b (fit "vmul_15" 1024 (by decide)) (fit "vmul_18" 1024 (by decide)) (by decide) (fit "vadd_3" 1024 (by decide))⟩

#axiomsClean executeOriginal21

attribute [local irreducible] runCandidate21 in
theorem executeCandidate21 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate21.surfaceBody "candidate_vadd_3" 1024 s t := by
  let next := runCandidate21 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameCandidate21 (withBf16Sums rest) 1024 s⟩
  rw [←widthCandidate21_exact]
  exact ⟨next.property,safeCandidate21 (withBf16Sums rest) 1024 s b (fit "candidate_vmul_13" 1024 (by decide)) (fit "candidate_vmul_16" 1024 (by decide)) (by decide) (fit "candidate_vadd_3" 1024 (by decide))⟩

#axiomsClean executeCandidate21

attribute [local irreducible] runOriginal21 runCandidate21 in
theorem agree21 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original21.surfaceBody "vadd_3" 1024 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate21.surfaceBody "candidate_vadd_3" 1024 t y)
    (read0 : Paired4 "vmul_15" "candidate_vmul_13" s t)
    (read1 : Paired4 "vmul_18" "candidate_vmul_16" s t)
    : Paired4 "vadd_3" "candidate_vadd_3" x y := by
  let x' := runOriginal21 (withBf16Sums rest) 1024 s
  let y' := runCandidate21 (withBf16Sums rest) 1024 t
  have leftRan : run (model (withBf16Sums rest)) original21.surfaceBody s=some x'.val := by
    rw [←widthOriginal21_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate21.surfaceBody t=some y'.val := by
    rw [←widthCandidate21_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired21 (withBf16Sums rest) s t read0 read1

#axiomsClean agree21
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
