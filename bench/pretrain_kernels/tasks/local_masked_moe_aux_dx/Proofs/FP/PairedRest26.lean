import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest26
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written26 : RegionPair := ⟨"vreciprocal","candidate_vreciprocal",1⟩

attribute [local irreducible] runOriginal26 runCandidate26 in
theorem pairedAt26 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 1) (cap_vmul_3 : 1 ≤ limits "vmul_3") (cap_candidate_vmul_4 : 1 ≤ limits "candidate_vmul_4") (cap_vreciprocal : 1 ≤ limits "vreciprocal") (cap_candidate_vreciprocal : 1 ≤ limits "candidate_vreciprocal") (same0 : ∀ off, off < 1 → s.mem "vmul_3" off = t.mem "candidate_vmul_4" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal26 rows).surfaceBody (widthCandidate26 rows).surfaceBody
      ⟨"vreciprocal","candidate_vreciprocal",rows⟩ s t a b := by
  have leftSafe := safeOriginal26 rest rows s limits cap_vmul_3 fit (fit.trans cap_vreciprocal)
  have rightSafe := safeCandidate26 rest rows t limits cap_candidate_vmul_4 fit (fit.trans cap_candidate_vreciprocal)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal26 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate26 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vreciprocal" i=b.mem "candidate_vreciprocal" i
    rw [ha,hb]
    exact values26 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal26 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate26 rest rows t r i outside

theorem pairedStage26 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_3 : 1 ≤ limits "vmul_3") (cap_candidate_vmul_4 : 1 ≤ limits "candidate_vmul_4") (cap_vreciprocal : 1 ≤ limits "vreciprocal") (cap_candidate_vreciprocal : 1 ≤ limits "candidate_vreciprocal") (same0 : ∀ off, off < 1 → s.mem "vmul_3" off = t.mem "candidate_vmul_4" off) :
    ∃ a b, StageResult (model rest) limits original26.surfaceBody candidate26.surfaceBody written26 s t a b := by
  simpa only [widthOriginal26_exact,widthCandidate26_exact,written26] using
    pairedAt26 rest limits s t 1 (Nat.le_refl _) cap_vmul_3 cap_candidate_vmul_4 cap_vreciprocal cap_candidate_vreciprocal same0

#axiomsClean pairedAt26

#axiomsClean pairedStage26
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
