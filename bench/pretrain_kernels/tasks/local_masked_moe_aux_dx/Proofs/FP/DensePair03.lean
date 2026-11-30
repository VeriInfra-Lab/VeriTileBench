import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix03
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written3 : RegionPair := ⟨"vsigmoid","candidate_vsigmoid",512⟩

attribute [local irreducible] runOriginal3 runCandidate3 in
theorem pairedAt3 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vto_copy : 512 ≤ limits "vto_copy") (cap_candidate_vto_copy : 512 ≤ limits "candidate_vto_copy") (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (same0 : ∀ off, off < 512 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal3 rows).surfaceBody (widthCandidate3 rows).surfaceBody
      ⟨"vsigmoid","candidate_vsigmoid",rows⟩ s t a b := by
  have leftSafe := safeOriginal3 rest rows s limits cap_vto_copy fit (fit.trans cap_vsigmoid)
  have rightSafe := safeCandidate3 rest rows t limits cap_candidate_vto_copy fit (fit.trans cap_candidate_vsigmoid)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal3 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate3 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsigmoid" i=b.mem "candidate_vsigmoid" i
    rw [ha,hb]
    exact values3 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal3 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate3 rest rows t r i outside

theorem pairedStage3 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy : 512 ≤ limits "vto_copy") (cap_candidate_vto_copy : 512 ≤ limits "candidate_vto_copy") (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (same0 : ∀ off, off < 512 → s.mem "vto_copy" off = t.mem "candidate_vto_copy" off) :
    ∃ a b, StageResult (model rest) limits original3.surfaceBody candidate3.surfaceBody written3 s t a b := by
  simpa only [widthOriginal3_exact,widthCandidate3_exact,written3] using
    pairedAt3 rest limits s t 512 (Nat.le_refl _) cap_vto_copy cap_candidate_vto_copy cap_vsigmoid cap_candidate_vsigmoid same0

#axiomsClean pairedAt3

#axiomsClean pairedStage3
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
