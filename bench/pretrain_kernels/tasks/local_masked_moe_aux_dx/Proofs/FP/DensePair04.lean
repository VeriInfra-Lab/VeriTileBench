import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix04
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written4 : RegionPair := ⟨"vsum_1","candidate_vsum_1",32⟩

attribute [local irreducible] runOriginal4 runCandidate4 in
theorem pairedAt4 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32) (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_vsum_1 : 32 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 32 ≤ limits "candidate_vsum_1") (same0 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal4 rows).surfaceBody (widthCandidate4 rows).surfaceBody
      ⟨"vsum_1","candidate_vsum_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal4 rest rows s limits cap_vsigmoid fit (fit.trans cap_vsum_1)
  have rightSafe := safeCandidate4 rest rows t limits cap_candidate_vsigmoid fit (fit.trans cap_candidate_vsum_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal4 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate4 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_1" i=b.mem "candidate_vsum_1" i
    rw [ha,hb]
    exact values4 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal4 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate4 rest rows t r i outside

theorem pairedStage4 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_vsum_1 : 32 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 32 ≤ limits "candidate_vsum_1") (same0 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) :
    ∃ a b, StageResult (model rest) limits original4.surfaceBody candidate4.surfaceBody written4 s t a b := by
  simpa only [widthOriginal4_exact,widthCandidate4_exact,written4] using
    pairedAt4 rest limits s t 32 (Nat.le_refl _) cap_vsigmoid cap_candidate_vsigmoid cap_vsum_1 cap_candidate_vsum_1 same0

#axiomsClean pairedAt4

#axiomsClean pairedStage4
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
