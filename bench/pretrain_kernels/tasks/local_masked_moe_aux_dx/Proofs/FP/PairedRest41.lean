import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest41
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written41 : RegionPair := ⟨"out","out",512⟩

attribute [local irreducible] runOriginal41 runCandidate41 in
theorem pairedAt41 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vto_copy_3 : 512 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 512 ≤ limits "candidate_vto_copy_3") (cap_out : 512 ≤ limits "out") (same0 : ∀ off, off < 512 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal41 rows).surfaceBody (widthCandidate41 rows).surfaceBody
      ⟨"out","out",rows⟩ s t a b := by
  have leftSafe := safeOriginal41 rest rows s limits cap_vto_copy_3 fit (fit.trans cap_out)
  have rightSafe := safeCandidate41 rest rows t limits cap_candidate_vto_copy_3 fit (fit.trans cap_out)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal41 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate41 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "out" i=b.mem "out" i
    rw [ha,hb]
    exact values41 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal41 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate41 rest rows t r i outside

theorem pairedStage41 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_3 : 512 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 512 ≤ limits "candidate_vto_copy_3") (cap_out : 512 ≤ limits "out") (same0 : ∀ off, off < 512 → s.mem "vto_copy_3" off = t.mem "candidate_vto_copy_3" off) :
    ∃ a b, StageResult (model rest) limits original41.surfaceBody candidate41.surfaceBody written41 s t a b := by
  simpa only [widthOriginal41_exact,widthCandidate41_exact,written41] using
    pairedAt41 rest limits s t 512 (Nat.le_refl _) cap_vto_copy_3 cap_candidate_vto_copy_3 cap_out same0

#axiomsClean pairedAt41

#axiomsClean pairedStage41
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
