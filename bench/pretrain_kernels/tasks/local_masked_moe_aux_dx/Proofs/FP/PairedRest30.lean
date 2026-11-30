import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest30
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written30 : RegionPair := ⟨"vmul_7","candidate_vmul_8",16⟩

attribute [local irreducible] runOriginal30 runCandidate30 in
theorem pairedAt30 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16) (cap_vmul_6 : 1 ≤ limits "vmul_6") (cap_vsum_2 : 16 ≤ limits "vsum_2") (cap_candidate_vmul_7 : 1 ≤ limits "candidate_vmul_7") (cap_candidate_vsum_2 : 16 ≤ limits "candidate_vsum_2") (cap_vmul_7 : 16 ≤ limits "vmul_7") (cap_candidate_vmul_8 : 16 ≤ limits "candidate_vmul_8") (same0 : ∀ off, off < 1 → s.mem "vmul_6" off = t.mem "candidate_vmul_7" off) (same1 : ∀ off, off < 16 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal30 rows).surfaceBody (widthCandidate30 rows).surfaceBody
      ⟨"vmul_7","candidate_vmul_8",rows⟩ s t a b := by
  have leftSafe := safeOriginal30 rest rows s limits cap_vmul_6 cap_vsum_2 fit (fit.trans cap_vmul_7)
  have rightSafe := safeCandidate30 rest rows t limits cap_candidate_vmul_7 cap_candidate_vsum_2 fit (fit.trans cap_candidate_vmul_8)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal30 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate30 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_7" i=b.mem "candidate_vmul_8" i
    rw [ha,hb]
    exact values30 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal30 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate30 rest rows t r i outside

theorem pairedStage30 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_6 : 1 ≤ limits "vmul_6") (cap_vsum_2 : 16 ≤ limits "vsum_2") (cap_candidate_vmul_7 : 1 ≤ limits "candidate_vmul_7") (cap_candidate_vsum_2 : 16 ≤ limits "candidate_vsum_2") (cap_vmul_7 : 16 ≤ limits "vmul_7") (cap_candidate_vmul_8 : 16 ≤ limits "candidate_vmul_8") (same0 : ∀ off, off < 1 → s.mem "vmul_6" off = t.mem "candidate_vmul_7" off) (same1 : ∀ off, off < 16 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) :
    ∃ a b, StageResult (model rest) limits original30.surfaceBody candidate30.surfaceBody written30 s t a b := by
  simpa only [widthOriginal30_exact,widthCandidate30_exact,written30] using
    pairedAt30 rest limits s t 16 (Nat.le_refl _) cap_vmul_6 cap_vsum_2 cap_candidate_vmul_7 cap_candidate_vsum_2 cap_vmul_7 cap_candidate_vmul_8 same0 same1

#axiomsClean pairedAt30

#axiomsClean pairedStage30
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
