import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest29
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written29 : RegionPair := ⟨"vmul_6","candidate_vmul_7",1⟩

attribute [local irreducible] runOriginal29 runCandidate29 in
theorem pairedAt29 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_vmul_4 : 1 ≤ limits "vmul_4") (cap_candidate_vmul_5 : 1 ≤ limits "candidate_vmul_5") (cap_vmul_6 : 1 ≤ limits "vmul_6") (cap_candidate_vmul_7 : 1 ≤ limits "candidate_vmul_7") (same0 : ∀ off, off < 1 → s.mem "vmul_4" off = t.mem "candidate_vmul_5" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal29 rows).surfaceBody (widthCandidate29 rows).surfaceBody
      ⟨"vmul_6","candidate_vmul_7",rows⟩ s t a b := by
  have leftSafe := safeOriginal29 rest rows s limits cap_vmul_4 fit (fit.trans cap_vmul_6)
  have rightSafe := safeCandidate29 rest rows t limits cap_candidate_vmul_5 fit (fit.trans cap_candidate_vmul_7)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal29 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate29 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_6" i=b.mem "candidate_vmul_7" i
    rw [ha,hb]
    exact values29 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal29 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate29 rest rows t r i outside

theorem pairedStage29 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_4 : 1 ≤ limits "vmul_4") (cap_candidate_vmul_5 : 1 ≤ limits "candidate_vmul_5") (cap_vmul_6 : 1 ≤ limits "vmul_6") (cap_candidate_vmul_7 : 1 ≤ limits "candidate_vmul_7") (same0 : ∀ off, off < 1 → s.mem "vmul_4" off = t.mem "candidate_vmul_5" off) :
    ∃ a b, StageResult (model rest) limits original29.surfaceBody candidate29.surfaceBody written29 s t a b := by
  simpa only [widthOriginal29_exact,widthCandidate29_exact,written29] using
    pairedAt29 rest limits s t 1 (Nat.le_refl _) cap_vmul_4 cap_candidate_vmul_5 cap_vmul_6 cap_candidate_vmul_7 same0

#axiomsClean pairedAt29

#axiomsClean pairedStage29
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
