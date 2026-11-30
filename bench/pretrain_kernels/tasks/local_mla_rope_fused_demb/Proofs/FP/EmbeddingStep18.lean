import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.EmbeddingPair18
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.FA4ShapeBF16SumModel
namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

attribute [local irreducible] runOriginal18 in
theorem executeOriginal18 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b original18.surfaceBody "vmul_17" 1024 s t := by
  let next := runOriginal18 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameOriginal18 (withBf16Sums rest) 1024 s⟩
  rw [←widthOriginal18_exact]
  exact ⟨next.property,safeOriginal18 (withBf16Sums rest) 1024 s b (fit "vneg" 1024 (by decide)) (fit "vto_copy_6" 1024 (by decide)) (by decide) (fit "vmul_17" 1024 (by decide))⟩

#axiomsClean executeOriginal18

attribute [local irreducible] runCandidate18 in
theorem executeCandidate18 (rest : Algebra Word) (b : RegionName→Nat) (fit : Caps b)
    (s : State Word) :
    ∃ t, WriteStep (model (withBf16Sums rest)) b candidate18.surfaceBody "candidate_vmul_15" 1024 s t := by
  let next := runCandidate18 (withBf16Sums rest) 1024 s
  refine ⟨next.val,?_,frameCandidate18 (withBf16Sums rest) 1024 s⟩
  rw [←widthCandidate18_exact]
  exact ⟨next.property,safeCandidate18 (withBf16Sums rest) 1024 s b (fit "candidate_vneg" 1024 (by decide)) (fit "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fit "candidate_vmul_15" 1024 (by decide))⟩

#axiomsClean executeCandidate18

attribute [local irreducible] runOriginal18 runCandidate18 in
theorem agree18 (rest : Algebra Word) (b : RegionName→Nat) (s t x y : State Word)
    (left : WriteStep (model (withBf16Sums rest)) b original18.surfaceBody "vmul_17" 1024 s x)
    (right : WriteStep (model (withBf16Sums rest)) b candidate18.surfaceBody "candidate_vmul_15" 1024 t y)
    (read0 : Paired4 "vneg" "candidate_vneg" s t)
    (read1 : Coefficients "vto_copy_6" "candidate_vto_copy_2" s t)
    : Paired4 "vmul_17" "candidate_vmul_15" x y := by
  let x' := runOriginal18 (withBf16Sums rest) 1024 s
  let y' := runCandidate18 (withBf16Sums rest) 1024 t
  have leftRan : run (model (withBf16Sums rest)) original18.surfaceBody s=some x'.val := by
    rw [←widthOriginal18_exact]
    exact x'.property
  have rightRan : run (model (withBf16Sums rest)) candidate18.surfaceBody t=some y'.val := by
    rw [←widthCandidate18_exact]
    exact y'.property
  rw [resultOfRun left leftRan,resultOfRun right rightRan]
  exact paired18 (withBf16Sums rest) s t read0 read1

#axiomsClean agree18
end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
