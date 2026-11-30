import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair19
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal19 in
theorem executeOriginal19 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original19.surfaceBody "vadd_2" 1024 s t := by
  let next := runOriginal19 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameOriginal19 (withBf16Sums rest) 1024 s⟩
  rw [←widthOriginal19_exact]
  exact ⟨next.property,safeOriginal19 (withBf16Sums rest) 1024 s b (fit "vmul_16" 1024 (by decide)) (fit "vmul_17" 1024 (by decide)) (by decide) (fit "vadd_2" 1024 (by decide))⟩

#axiomsClean executeOriginal19

attribute [local irreducible] runCandidate19 in
theorem executeCandidate19 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate19.surfaceBody "candidate_vadd_2" 1024 s t := by
  let next := runCandidate19 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameCandidate19 (withBf16Sums rest) 1024 s⟩
  rw [←widthCandidate19_exact]
  exact ⟨next.property,safeCandidate19 (withBf16Sums rest) 1024 s b (fit "candidate_vmul_14" 1024 (by decide)) (fit "candidate_vmul_15" 1024 (by decide)) (by decide) (fit "candidate_vadd_2" 1024 (by decide))⟩

#axiomsClean executeCandidate19

attribute [local irreducible] runOriginal19 runCandidate19 in
theorem agree19 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original19.surfaceBody "vadd_2" 1024 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate19.surfaceBody "candidate_vadd_2" 1024 t y)
    (read0 : Paired4 "vmul_16" "candidate_vmul_14" s t)
    (read1 : Paired4 "vmul_17" "candidate_vmul_15" s t)
    : Paired4 "vadd_2" "candidate_vadd_2" x y := by
  let x' := runOriginal19 (withBf16Sums rest) 1024 s
  let y' := runCandidate19 (withBf16Sums rest) 1024 t
  have leftRan : run (model (withBf16Sums rest)) original19.surfaceBody s=some x'.val := by
    rw [←widthOriginal19_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate19.surfaceBody t=some y'.val := by
    rw [←widthCandidate19_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired19 (withBf16Sums rest) s t read0 read1

#axiomsClean agree19
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
