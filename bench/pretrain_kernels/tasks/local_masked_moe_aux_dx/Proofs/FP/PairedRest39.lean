import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest39
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written39 : RegionPair := ⟨"vsigmoid_backward","candidate_vsigmoid_backward",512⟩

attribute [local irreducible] runOriginal39 runCandidate39 in
theorem pairedAt39 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vadd_1 : 512 ≤ limits "vadd_1") (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_candidate_vadd_1 : 512 ≤ limits "candidate_vadd_1") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward : 512 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 512 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 512 → s.mem "vadd_1" off = t.mem "candidate_vadd_1" off) (same1 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal39 rows).surfaceBody (widthCandidate39 rows).surfaceBody
      ⟨"vsigmoid_backward","candidate_vsigmoid_backward",rows⟩ s t a b := by
  have leftSafe := safeOriginal39 rest rows s limits cap_vadd_1 cap_vsigmoid fit (fit.trans cap_vsigmoid_backward)
  have rightSafe := safeCandidate39 rest rows t limits cap_candidate_vadd_1 cap_candidate_vsigmoid fit (fit.trans cap_candidate_vsigmoid_backward)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal39 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate39 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsigmoid_backward" i=b.mem "candidate_vsigmoid_backward" i
    rw [ha,hb]
    exact values39 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal39 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate39 rest rows t r i outside

theorem pairedStage39 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_1 : 512 ≤ limits "vadd_1") (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_candidate_vadd_1 : 512 ≤ limits "candidate_vadd_1") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_vsigmoid_backward : 512 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 512 ≤ limits "candidate_vsigmoid_backward") (same0 : ∀ off, off < 512 → s.mem "vadd_1" off = t.mem "candidate_vadd_1" off) (same1 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits original39.surfaceBody candidate39.surfaceBody written39 s t a b := by
  simpa only [widthOriginal39_exact,widthCandidate39_exact,written39] using
    pairedAt39 rest limits s t 512 (Nat.le_refl _) cap_vadd_1 cap_vsigmoid cap_candidate_vadd_1 cap_candidate_vsigmoid cap_vsigmoid_backward cap_candidate_vsigmoid_backward same0 same1

#axiomsClean pairedAt39

#axiomsClean pairedStage39
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
