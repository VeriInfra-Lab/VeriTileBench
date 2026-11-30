import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest22
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written22 : RegionPair := ⟨"vmul_1","candidate_vmul_2",16⟩

attribute [local irreducible] runOriginal22 runCandidate22 in
theorem pairedAt22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16) (cap_vsum_4 : 16 ≤ limits "vsum_4") (cap_vsum_2 : 16 ≤ limits "vsum_2") (cap_candidate_vsum_5 : 16 ≤ limits "candidate_vsum_5") (cap_candidate_vsum_2 : 16 ≤ limits "candidate_vsum_2") (cap_vmul_1 : 16 ≤ limits "vmul_1") (cap_candidate_vmul_2 : 16 ≤ limits "candidate_vmul_2") (same0 : ∀ off, off < 16 → s.mem "vsum_4" off = t.mem "candidate_vsum_5" off) (same1 : ∀ off, off < 16 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal22 rows).surfaceBody (widthCandidate22 rows).surfaceBody
      ⟨"vmul_1","candidate_vmul_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal22 rest rows s limits cap_vsum_4 cap_vsum_2 fit (fit.trans cap_vmul_1)
  have rightSafe := safeCandidate22 rest rows t limits cap_candidate_vsum_5 cap_candidate_vsum_2 fit (fit.trans cap_candidate_vmul_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal22 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate22 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_1" i=b.mem "candidate_vmul_2" i
    rw [ha,hb]
    exact values22 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal22 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate22 rest rows t r i outside

theorem pairedStage22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsum_4 : 16 ≤ limits "vsum_4") (cap_vsum_2 : 16 ≤ limits "vsum_2") (cap_candidate_vsum_5 : 16 ≤ limits "candidate_vsum_5") (cap_candidate_vsum_2 : 16 ≤ limits "candidate_vsum_2") (cap_vmul_1 : 16 ≤ limits "vmul_1") (cap_candidate_vmul_2 : 16 ≤ limits "candidate_vmul_2") (same0 : ∀ off, off < 16 → s.mem "vsum_4" off = t.mem "candidate_vsum_5" off) (same1 : ∀ off, off < 16 → s.mem "vsum_2" off = t.mem "candidate_vsum_2" off) :
    ∃ a b, StageResult (model rest) limits original22.surfaceBody candidate22.surfaceBody written22 s t a b := by
  simpa only [widthOriginal22_exact,widthCandidate22_exact,written22] using
    pairedAt22 rest limits s t 16 (Nat.le_refl _) cap_vsum_4 cap_vsum_2 cap_candidate_vsum_5 cap_candidate_vsum_2 cap_vmul_1 cap_candidate_vmul_2 same0 same1

#axiomsClean pairedAt22

#axiomsClean pairedStage22
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
