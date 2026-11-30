import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest28
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written28 : RegionPair := ⟨"vmul_5","candidate_vmul_6",1⟩

attribute [local irreducible] runOriginal28 runCandidate28 in
theorem pairedAt28 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_vsum_5 : 1 ≤ limits "vsum_5") (cap_vmul_4 : 1 ≤ limits "vmul_4") (cap_candidate_vsum_6 : 1 ≤ limits "candidate_vsum_6") (cap_candidate_vmul_5 : 1 ≤ limits "candidate_vmul_5") (cap_vmul_5 : 1 ≤ limits "vmul_5") (cap_candidate_vmul_6 : 1 ≤ limits "candidate_vmul_6") (same0 : ∀ off, off < 1 → s.mem "vsum_5" off = t.mem "candidate_vsum_6" off) (same1 : ∀ off, off < 1 → s.mem "vmul_4" off = t.mem "candidate_vmul_5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal28 rows).surfaceBody (widthCandidate28 rows).surfaceBody
      ⟨"vmul_5","candidate_vmul_6",rows⟩ s t a b := by
  have leftSafe := safeOriginal28 rest rows s limits cap_vsum_5 cap_vmul_4 fit (fit.trans cap_vmul_5)
  have rightSafe := safeCandidate28 rest rows t limits cap_candidate_vsum_6 cap_candidate_vmul_5 fit (fit.trans cap_candidate_vmul_6)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal28 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate28 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_5" i=b.mem "candidate_vmul_6" i
    rw [ha,hb]
    exact values28 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal28 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate28 rest rows t r i outside

theorem pairedStage28 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_5 : 1 ≤ limits "vsum_5") (cap_vmul_4 : 1 ≤ limits "vmul_4") (cap_candidate_vsum_6 : 1 ≤ limits "candidate_vsum_6") (cap_candidate_vmul_5 : 1 ≤ limits "candidate_vmul_5") (cap_vmul_5 : 1 ≤ limits "vmul_5") (cap_candidate_vmul_6 : 1 ≤ limits "candidate_vmul_6") (same0 : ∀ off, off < 1 → s.mem "vsum_5" off = t.mem "candidate_vsum_6" off) (same1 : ∀ off, off < 1 → s.mem "vmul_4" off = t.mem "candidate_vmul_5" off) :
    ∃ a b, StageResult (model rest) limits original28.surfaceBody candidate28.surfaceBody written28 s t a b := by
  simpa only [widthOriginal28_exact,widthCandidate28_exact,written28] using
    pairedAt28 rest limits s t 1 (Nat.le_refl _) cap_vsum_5 cap_vmul_4 cap_candidate_vsum_6 cap_candidate_vmul_5 cap_vmul_5 cap_candidate_vmul_6 same0 same1

#axiomsClean pairedAt28

#axiomsClean pairedStage28
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
