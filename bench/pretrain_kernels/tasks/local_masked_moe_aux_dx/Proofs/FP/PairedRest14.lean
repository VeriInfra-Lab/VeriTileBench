import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest14
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written14 : RegionPair := ⟨"vbitwise_not","candidate_vbitwise_not",32⟩

attribute [local irreducible] runOriginal14 runCandidate14 in
theorem pairedAt14 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32) (cap_vge : 32 ≤ limits "vge") (cap_candidate_vge : 32 ≤ limits "candidate_vge") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (same0 : ∀ off, off < 32 → s.mem "vge" off = t.mem "candidate_vge" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal14 rows).surfaceBody (widthCandidate14 rows).surfaceBody
      ⟨"vbitwise_not","candidate_vbitwise_not",rows⟩ s t a b := by
  have leftSafe := safeOriginal14 rest rows s limits cap_vge fit (fit.trans cap_vbitwise_not)
  have rightSafe := safeCandidate14 rest rows t limits cap_candidate_vge fit (fit.trans cap_candidate_vbitwise_not)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal14 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate14 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vbitwise_not" i=b.mem "candidate_vbitwise_not" i
    rw [ha,hb]
    exact values14 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal14 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate14 rest rows t r i outside

theorem pairedStage14 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vge : 32 ≤ limits "vge") (cap_candidate_vge : 32 ≤ limits "candidate_vge") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (same0 : ∀ off, off < 32 → s.mem "vge" off = t.mem "candidate_vge" off) :
    ∃ a b, StageResult (model rest) limits original14.surfaceBody candidate14.surfaceBody written14 s t a b := by
  simpa only [widthOriginal14_exact,widthCandidate14_exact,written14] using
    pairedAt14 rest limits s t 32 (Nat.le_refl _) cap_vge cap_candidate_vge cap_vbitwise_not cap_candidate_vbitwise_not same0

#axiomsClean pairedAt14

#axiomsClean pairedStage14
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
