import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest27
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written27 : RegionPair := ⟨"vmul_4","candidate_vmul_5",1⟩

attribute [local irreducible] runOriginal27 runCandidate27 in
theorem pairedAt27 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_vreciprocal : 1 ≤ limits "vreciprocal") (cap_candidate_vreciprocal : 1 ≤ limits "candidate_vreciprocal") (cap_vmul_4 : 1 ≤ limits "vmul_4") (cap_candidate_vmul_5 : 1 ≤ limits "candidate_vmul_5") (same0 : ∀ off, off < 1 → s.mem "vreciprocal" off = t.mem "candidate_vreciprocal" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal27 rows).surfaceBody (widthCandidate27 rows).surfaceBody
      ⟨"vmul_4","candidate_vmul_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal27 rest rows s limits cap_vreciprocal fit (fit.trans cap_vmul_4)
  have rightSafe := safeCandidate27 rest rows t limits cap_candidate_vreciprocal fit (fit.trans cap_candidate_vmul_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal27 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate27 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_4" i=b.mem "candidate_vmul_5" i
    rw [ha,hb]
    exact values27 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal27 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate27 rest rows t r i outside

theorem pairedStage27 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vreciprocal : 1 ≤ limits "vreciprocal") (cap_candidate_vreciprocal : 1 ≤ limits "candidate_vreciprocal") (cap_vmul_4 : 1 ≤ limits "vmul_4") (cap_candidate_vmul_5 : 1 ≤ limits "candidate_vmul_5") (same0 : ∀ off, off < 1 → s.mem "vreciprocal" off = t.mem "candidate_vreciprocal" off) :
    ∃ a b, StageResult (model rest) limits original27.surfaceBody candidate27.surfaceBody written27 s t a b := by
  simpa only [widthOriginal27_exact,widthCandidate27_exact,written27] using
    pairedAt27 rest limits s t 1 (Nat.le_refl _) cap_vreciprocal cap_candidate_vreciprocal cap_vmul_4 cap_candidate_vmul_5 same0

#axiomsClean pairedAt27

#axiomsClean pairedStage27
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
