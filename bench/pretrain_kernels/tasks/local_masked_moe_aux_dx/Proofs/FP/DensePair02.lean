import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix02
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written2 : RegionPair := ⟨"vto_copy","candidate_vto_copy",512⟩

attribute [local irreducible] runOriginal2 runCandidate2 in
theorem pairedAt2 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_input0 : 512 ≤ limits "input0") (cap_vto_copy : 512 ≤ limits "vto_copy") (cap_candidate_vto_copy : 512 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 512 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal2 rows).surfaceBody (widthCandidate2 rows).surfaceBody
      ⟨"vto_copy","candidate_vto_copy",rows⟩ s t a b := by
  have leftSafe := safeOriginal2 rest rows s limits cap_input0 fit (fit.trans cap_vto_copy)
  have rightSafe := safeCandidate2 rest rows t limits cap_input0 fit (fit.trans cap_candidate_vto_copy)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal2 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate2 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy" i=b.mem "candidate_vto_copy" i
    rw [ha,hb]
    exact values2 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal2 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate2 rest rows t r i outside

theorem pairedStage2 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 512 ≤ limits "input0") (cap_vto_copy : 512 ≤ limits "vto_copy") (cap_candidate_vto_copy : 512 ≤ limits "candidate_vto_copy") (same0 : ∀ off, off < 512 → s.mem "input0" off = t.mem "input0" off) :
    ∃ a b, StageResult (model rest) limits original2.surfaceBody candidate2.surfaceBody written2 s t a b := by
  simpa only [widthOriginal2_exact,widthCandidate2_exact,written2] using
    pairedAt2 rest limits s t 512 (Nat.le_refl _) cap_input0 cap_vto_copy cap_candidate_vto_copy same0

#axiomsClean pairedAt2

#axiomsClean pairedStage2
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
