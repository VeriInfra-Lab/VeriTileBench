import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest25
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written25 : RegionPair := ⟨"vmul_3","candidate_vmul_4",1⟩

attribute [local irreducible] runOriginal25 runCandidate25 in
theorem pairedAt25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_vmul_2 : 1 ≤ limits "vmul_2") (cap_vclamp_min : 1 ≤ limits "vclamp_min") (cap_candidate_vmul_3 : 1 ≤ limits "candidate_vmul_3") (cap_candidate_vclamp_min_1 : 1 ≤ limits "candidate_vclamp_min_1") (cap_vmul_3 : 1 ≤ limits "vmul_3") (cap_candidate_vmul_4 : 1 ≤ limits "candidate_vmul_4") (same0 : ∀ off, off < 1 → s.mem "vmul_2" off = t.mem "candidate_vmul_3" off) (same1 : ∀ off, off < 1 → s.mem "vclamp_min" off = t.mem "candidate_vclamp_min_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal25 rows).surfaceBody (widthCandidate25 rows).surfaceBody
      ⟨"vmul_3","candidate_vmul_4",rows⟩ s t a b := by
  have leftSafe := safeOriginal25 rest rows s limits cap_vmul_2 cap_vclamp_min fit (fit.trans cap_vmul_3)
  have rightSafe := safeCandidate25 rest rows t limits cap_candidate_vmul_3 cap_candidate_vclamp_min_1 fit (fit.trans cap_candidate_vmul_4)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal25 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate25 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_3" i=b.mem "candidate_vmul_4" i
    rw [ha,hb]
    exact values25 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal25 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate25 rest rows t r i outside

theorem pairedStage25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_2 : 1 ≤ limits "vmul_2") (cap_vclamp_min : 1 ≤ limits "vclamp_min") (cap_candidate_vmul_3 : 1 ≤ limits "candidate_vmul_3") (cap_candidate_vclamp_min_1 : 1 ≤ limits "candidate_vclamp_min_1") (cap_vmul_3 : 1 ≤ limits "vmul_3") (cap_candidate_vmul_4 : 1 ≤ limits "candidate_vmul_4") (same0 : ∀ off, off < 1 → s.mem "vmul_2" off = t.mem "candidate_vmul_3" off) (same1 : ∀ off, off < 1 → s.mem "vclamp_min" off = t.mem "candidate_vclamp_min_1" off) :
    ∃ a b, StageResult (model rest) limits original25.surfaceBody candidate25.surfaceBody written25 s t a b := by
  simpa only [widthOriginal25_exact,widthCandidate25_exact,written25] using
    pairedAt25 rest limits s t 1 (Nat.le_refl _) cap_vmul_2 cap_vclamp_min cap_candidate_vmul_3 cap_candidate_vclamp_min_1 cap_vmul_3 cap_candidate_vmul_4 same0 same1

#axiomsClean pairedAt25

#axiomsClean pairedStage25
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
