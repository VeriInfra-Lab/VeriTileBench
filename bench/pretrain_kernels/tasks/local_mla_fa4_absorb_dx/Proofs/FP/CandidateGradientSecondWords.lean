import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientSecondCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientSecondWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf headLane headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open CandidateScores (backend)
open CandidateGradientFirstCasts (Stage stageRows widened)
open CandidateGradientSecondCasts (address address_fit inputRegion outputRegion offset execute)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private theorem widen_head (rest : Algebra Word) (query lane : Bool) :
    widened (backend rest) (bf (headLane query lane)) = fp (headLane32 query lane) := by
  simp only [widened, read_bf]
  rfl

private theorem widen_zero (rest : Algebra Word) : widened (backend rest) (bf plus16) = fp zero32 := by
  simp only [widened, read_bf]
  have cast : FP.cast .fp32 .ieeeValue plus16 = zero32 := by decide +kernel
  exact congrArg fp cast

private def headStage (query : Bool) : Stage := if query then .query else .key

private theorem head_rows (query : Bool) : stageRows (headStage query) = 196608 := by
  cases query <;> rfl

private theorem address_lane (query : Bool) (i : Nat) : address (headStage query) i % 192 = i % 192 := by
  cases query <;> simp only [headStage, Bool.false_eq_true, if_false, if_true, address] <;> omega

attribute [local irreducible] Kernels.candidate in
theorem heads (rest : Algebra Word) (s : State Word) (query : Bool)
    (words : MemoryAs s (inputRegion (headStage query)) 393216
      (fun i => bf (headLane query (decide (i % 192 = 0))))) :
    ∃ t, Trace (backend rest) WitnessBounds.bounds
      ((Kernels.candidate.surfaceBody.drop (offset (headStage query))).take 5) s t ∧
      MemoryAs t (outputRegion (headStage query)) 196608
        (fun i => fp (headLane32 query (decide (i % 192 = 0)))) := by
  obtain ⟨t, ran, cells⟩ := execute (backend rest) (headStage query) s
  have fit (i : Nat) : address (headStage query) i < 393216 := by
    simpa only [head_rows] using address_fit (headStage query) i
  refine ⟨t, ran, fun i live => (cells i (by simpa only [head_rows] using live)).trans ?_⟩
  dsimp only
  rw [words _ (fit i)]
  dsimp only
  rw [address_lane query i]
  exact widen_head rest query (decide (i % 192 = 0))

attribute [local irreducible] Kernels.candidate in
theorem zeros (rest : Algebra Word) (s : State Word) (stage : Stage)
    (words : MemoryAs s (inputRegion stage) (2 * stageRows stage) (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) WitnessBounds.bounds ((Kernels.candidate.surfaceBody.drop (offset stage)).take 5) s t ∧
      MemoryAs t (outputRegion stage) (stageRows stage) (fun _ => fp zero32) := by
  obtain ⟨t, ran, cells⟩ := execute (backend rest) stage s
  refine ⟨t, ran, fun i live => (cells i live).trans ?_⟩
  dsimp only
  rw [words _ (address_fit stage i)]
  exact widen_zero rest

#axiomsClean heads
#axiomsClean zeros
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientSecondWords
