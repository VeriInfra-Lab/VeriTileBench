import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest24
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written24 : RegionPair := ⟨"vmul_2","candidate_vmul_3",1⟩

attribute [local irreducible] runOriginal24 runCandidate24 in
theorem pairedAt24 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_vclamp_min : 1 ≤ limits "vclamp_min") (cap_candidate_vclamp_min : 1 ≤ limits "candidate_vclamp_min") (cap_vmul_2 : 1 ≤ limits "vmul_2") (cap_candidate_vmul_3 : 1 ≤ limits "candidate_vmul_3") (same0 : ∀ off, off < 1 → s.mem "vclamp_min" off = t.mem "candidate_vclamp_min" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal24 rows).surfaceBody (widthCandidate24 rows).surfaceBody
      ⟨"vmul_2","candidate_vmul_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal24 rest rows s limits cap_vclamp_min fit (fit.trans cap_vmul_2)
  have rightSafe := safeCandidate24 rest rows t limits cap_candidate_vclamp_min fit (fit.trans cap_candidate_vmul_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal24 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate24 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_2" i=b.mem "candidate_vmul_3" i
    rw [ha,hb]
    exact values24 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal24 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate24 rest rows t r i outside

theorem pairedStage24 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vclamp_min : 1 ≤ limits "vclamp_min") (cap_candidate_vclamp_min : 1 ≤ limits "candidate_vclamp_min") (cap_vmul_2 : 1 ≤ limits "vmul_2") (cap_candidate_vmul_3 : 1 ≤ limits "candidate_vmul_3") (same0 : ∀ off, off < 1 → s.mem "vclamp_min" off = t.mem "candidate_vclamp_min" off) :
    ∃ a b, StageResult (model rest) limits original24.surfaceBody candidate24.surfaceBody written24 s t a b := by
  simpa only [widthOriginal24_exact,widthCandidate24_exact,written24] using
    pairedAt24 rest limits s t 1 (Nat.le_refl _) cap_vclamp_min cap_candidate_vclamp_min cap_vmul_2 cap_candidate_vmul_3 same0

#axiomsClean pairedAt24

#axiomsClean pairedStage24
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
