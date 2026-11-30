import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest31
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written31 : RegionPair := ⟨"vmul_8","candidate_vmul_9",512⟩

attribute [local irreducible] runOriginal31 runCandidate31 in
theorem pairedAt31 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vmul_7 : 16 ≤ limits "vmul_7") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vmul_8 : 16 ≤ limits "candidate_vmul_8") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (cap_vmul_8 : 512 ≤ limits "vmul_8") (cap_candidate_vmul_9 : 512 ≤ limits "candidate_vmul_9") (same0 : ∀ off, off < 16 → s.mem "vmul_7" off = t.mem "candidate_vmul_8" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off = t.mem "candidate_vbitwise_not" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal31 rows).surfaceBody (widthCandidate31 rows).surfaceBody
      ⟨"vmul_8","candidate_vmul_9",rows⟩ s t a b := by
  have leftSafe := safeOriginal31 rest rows s limits cap_vmul_7 cap_vbitwise_not fit (fit.trans cap_vmul_8)
  have rightSafe := safeCandidate31 rest rows t limits cap_candidate_vmul_8 cap_candidate_vbitwise_not fit (fit.trans cap_candidate_vmul_9)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal31 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate31 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_8" i=b.mem "candidate_vmul_9" i
    rw [ha,hb]
    exact values31 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal31 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate31 rest rows t r i outside

theorem pairedStage31 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_7 : 16 ≤ limits "vmul_7") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vmul_8 : 16 ≤ limits "candidate_vmul_8") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (cap_vmul_8 : 512 ≤ limits "vmul_8") (cap_candidate_vmul_9 : 512 ≤ limits "candidate_vmul_9") (same0 : ∀ off, off < 16 → s.mem "vmul_7" off = t.mem "candidate_vmul_8" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off = t.mem "candidate_vbitwise_not" off) :
    ∃ a b, StageResult (model rest) limits original31.surfaceBody candidate31.surfaceBody written31 s t a b := by
  simpa only [widthOriginal31_exact,widthCandidate31_exact,written31] using
    pairedAt31 rest limits s t 512 (Nat.le_refl _) cap_vmul_7 cap_vbitwise_not cap_candidate_vmul_8 cap_candidate_vbitwise_not cap_vmul_8 cap_candidate_vmul_9 same0 same1

#axiomsClean pairedAt31

#axiomsClean pairedStage31
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
