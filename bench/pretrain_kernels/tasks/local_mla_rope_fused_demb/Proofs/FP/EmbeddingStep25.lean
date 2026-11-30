import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair25
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal25 in
theorem executeOriginal25 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original25.surfaceBody "out" 2048 s t := by
  let next := runOriginal25 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameOriginal25 (withBf16Sums rest) 2048 s⟩
  rw [←widthOriginal25_exact]
  exact ⟨next.property,safeOriginal25 (withBf16Sums rest) 2048 s b (fit "vadd_4" 2048 (by decide)) (by decide) (fit "out" 2048 (by decide))⟩

#axiomsClean executeOriginal25

attribute [local irreducible] runCandidate25 in
theorem executeCandidate25 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate25.surfaceBody "out" 2048 s t := by
  let next := runCandidate25 (withBf16Sums rest) 2048 s
  refine ⟨next.val,?_,frameCandidate25 (withBf16Sums rest) 2048 s⟩
  rw [←widthCandidate25_exact]
  exact ⟨next.property,safeCandidate25 (withBf16Sums rest) 2048 s b (fit "candidate_vadd_4" 2048 (by decide)) (by decide) (fit "out" 2048 (by decide))⟩

#axiomsClean executeCandidate25

attribute [local irreducible] runOriginal25 runCandidate25 in
theorem agree25 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original25.surfaceBody "out" 2048 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate25.surfaceBody "out" 2048 t y)
    (read0 : Paired8 "vadd_4" "candidate_vadd_4" s t)
    : ∀ j, j<2048 → x.mem "out" j=y.mem "out" j := by
  let x' := runOriginal25 (withBf16Sums rest) 2048 s
  let y' := runCandidate25 (withBf16Sums rest) 2048 t
  have leftRan : run (model (withBf16Sums rest)) original25.surfaceBody s=some x'.val := by
    rw [←widthOriginal25_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate25.surfaceBody t=some y'.val := by
    rw [←widthCandidate25_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired25 (withBf16Sums rest) s t read0

#axiomsClean agree25
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
