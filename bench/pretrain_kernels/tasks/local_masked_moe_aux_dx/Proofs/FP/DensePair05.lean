import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix05
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written5 : RegionPair := ⟨"vadd","candidate_vadd",32⟩

attribute [local irreducible] runOriginal5 runCandidate5 in
theorem pairedAt5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32) (cap_vsum_1 : 32 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 32 ≤ limits "candidate_vsum_1") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (same0 : ∀ off, off < 32 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal5 rows).surfaceBody (widthCandidate5 rows).surfaceBody
      ⟨"vadd","candidate_vadd",rows⟩ s t a b := by
  have leftSafe := safeOriginal5 rest rows s limits cap_vsum_1 fit (fit.trans cap_vadd)
  have rightSafe := safeCandidate5 rest rows t limits cap_candidate_vsum_1 fit (fit.trans cap_candidate_vadd)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal5 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate5 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd" i=b.mem "candidate_vadd" i
    rw [ha,hb]
    exact values5 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal5 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate5 rest rows t r i outside

theorem pairedStage5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_1 : 32 ≤ limits "vsum_1") (cap_candidate_vsum_1 : 32 ≤ limits "candidate_vsum_1") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (same0 : ∀ off, off < 32 → s.mem "vsum_1" off = t.mem "candidate_vsum_1" off) :
    ∃ a b, StageResult (model rest) limits original5.surfaceBody candidate5.surfaceBody written5 s t a b := by
  simpa only [widthOriginal5_exact,widthCandidate5_exact,written5] using
    pairedAt5 rest limits s t 32 (Nat.le_refl _) cap_vsum_1 cap_candidate_vsum_1 cap_vadd cap_candidate_vadd same0

#axiomsClean pairedAt5

#axiomsClean pairedStage5
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
