import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientSecondCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientSecondWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf headLane headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open CandidateGradientFirstCasts (Stage widened)
open CandidateGradientSecondCasts (address address_fit inputRegion outputRegion offset execute)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private theorem address_lane (i : Nat) : address i % 256 = i % 256 := by
  unfold address CandidateGradientFirstCasts.address
  omega

private theorem widen_head (rest : Algebra Word) (query lane : Bool) :
    widened (backend rest) (bf (headLane query lane)) = fp (headLane32 query lane) := by
  simp only [widened, read_bf]
  rfl

private theorem widen_zero (rest : Algebra Word) : widened (backend rest) (bf plus16) = fp zero32 := by
  simp only [widened, read_bf]
  have cast : FP.cast .fp32 .ieeeValue plus16 = zero32 := by decide +kernel
  exact congrArg fp cast

private def headStage (query : Bool) : Stage := if query then .query else .key

attribute [local irreducible] Kernels.candidate in
theorem heads (rest : Algebra Word) (s : State Word) (query : Bool)
    (words : MemoryAs s (inputRegion (headStage query)) 524288
      (fun i => bf (headLane query (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) WitnessInput.bounds
      ((Kernels.candidate.surfaceBody.drop (offset (headStage query))).take 5) s t ∧
      MemoryAs t (outputRegion (headStage query)) 262144
        (fun i => fp (headLane32 query (decide (i % 256 = 0)))) := by
  obtain ⟨t, ran, cells⟩ := execute (backend rest) (headStage query) s
  refine ⟨t, ran, fun i live => (cells i live).trans ?_⟩
  dsimp only
  rw [words _ (address_fit i)]
  dsimp only
  rw [address_lane]
  exact widen_head rest query (decide (i % 256 = 0))

attribute [local irreducible] Kernels.candidate in
theorem zeros (rest : Algebra Word) (s : State Word) (stage : Stage)
    (words : MemoryAs s (inputRegion stage) 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop (offset stage)).take 5) s t ∧
      MemoryAs t (outputRegion stage) 262144 (fun _ => fp zero32) := by
  obtain ⟨t, ran, cells⟩ := execute (backend rest) stage s
  refine ⟨t, ran, fun i live => (cells i live).trans ?_⟩
  dsimp only
  rw [words _ (address_fit i)]
  exact widen_zero rest

#axiomsClean heads
#axiomsClean zeros
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientSecondWords
