import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix00
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written0 : RegionPair := ⟨"literal_nan","candidate_literal_nan",1⟩

attribute [local irreducible] runOriginal0 runCandidate0 in
theorem pairedAt0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_literal_nan : 1 ≤ limits "literal_nan") (cap_candidate_literal_nan : 1 ≤ limits "candidate_literal_nan")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal0 rows).surfaceBody (widthCandidate0 rows).surfaceBody
      ⟨"literal_nan","candidate_literal_nan",rows⟩ s t a b := by
  have leftSafe := safeOriginal0 rest rows s limits  fit (fit.trans cap_literal_nan)
  have rightSafe := safeCandidate0 rest rows t limits  fit (fit.trans cap_candidate_literal_nan)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal0 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate0 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "literal_nan" i=b.mem "candidate_literal_nan" i
    rw [ha,hb]
    exact values0 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal0 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate0 rest rows t r i outside

theorem pairedStage0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_literal_nan : 1 ≤ limits "literal_nan") (cap_candidate_literal_nan : 1 ≤ limits "candidate_literal_nan")  :
    ∃ a b, StageResult (model rest) limits original0.surfaceBody candidate0.surfaceBody written0 s t a b := by
  simpa only [widthOriginal0_exact,widthCandidate0_exact,written0] using
    pairedAt0 rest limits s t 1 (Nat.le_refl _) cap_literal_nan cap_candidate_literal_nan

#axiomsClean pairedAt0

#axiomsClean pairedStage0
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
