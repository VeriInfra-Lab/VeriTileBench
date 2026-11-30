import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest40
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written40 : RegionPair := ⟨"vto_copy_3","candidate_vto_copy_3",512⟩

attribute [local irreducible] runOriginal40 runCandidate40 in
theorem pairedAt40 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vsigmoid_backward : 512 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 512 ≤ limits "candidate_vsigmoid_backward") (cap_vto_copy_3 : 512 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 512 ≤ limits "candidate_vto_copy_3") (same0 : ∀ off, off < 512 → s.mem "vsigmoid_backward" off = t.mem "candidate_vsigmoid_backward" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal40 rows).surfaceBody (widthCandidate40 rows).surfaceBody
      ⟨"vto_copy_3","candidate_vto_copy_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal40 rest rows s limits cap_vsigmoid_backward fit (fit.trans cap_vto_copy_3)
  have rightSafe := safeCandidate40 rest rows t limits cap_candidate_vsigmoid_backward fit (fit.trans cap_candidate_vto_copy_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal40 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate40 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_3" i=b.mem "candidate_vto_copy_3" i
    rw [ha,hb]
    exact values40 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal40 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate40 rest rows t r i outside

theorem pairedStage40 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsigmoid_backward : 512 ≤ limits "vsigmoid_backward") (cap_candidate_vsigmoid_backward : 512 ≤ limits "candidate_vsigmoid_backward") (cap_vto_copy_3 : 512 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 512 ≤ limits "candidate_vto_copy_3") (same0 : ∀ off, off < 512 → s.mem "vsigmoid_backward" off = t.mem "candidate_vsigmoid_backward" off) :
    ∃ a b, StageResult (model rest) limits original40.surfaceBody candidate40.surfaceBody written40 s t a b := by
  simpa only [widthOriginal40_exact,widthCandidate40_exact,written40] using
    pairedAt40 rest limits s t 512 (Nat.le_refl _) cap_vsigmoid_backward cap_candidate_vsigmoid_backward cap_vto_copy_3 cap_candidate_vto_copy_3 same0

#axiomsClean pairedAt40

#axiomsClean pairedStage40
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
