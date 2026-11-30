import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest11
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written11 : RegionPair := ⟨"vto_copy_1","candidate_vto_copy_1",512⟩

attribute [local irreducible] runOriginal11 runCandidate11 in
theorem pairedAt11 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vto_copy_1 : 512 ≤ limits "vto_copy_1") (cap_candidate_vto_copy_1 : 512 ≤ limits "candidate_vto_copy_1")  :
    ∃ a b, StageResult (model rest) limits (widthOriginal11 rows).surfaceBody (widthCandidate11 rows).surfaceBody
      ⟨"vto_copy_1","candidate_vto_copy_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal11 rest rows s limits  fit (fit.trans cap_vto_copy_1)
  have rightSafe := safeCandidate11 rest rows t limits  fit (fit.trans cap_candidate_vto_copy_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal11 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate11 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_1" i=b.mem "candidate_vto_copy_1" i
    rw [ha,hb]
    exact values11 rest rows s t fit  (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal11 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate11 rest rows t r i outside

theorem pairedStage11 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_1 : 512 ≤ limits "vto_copy_1") (cap_candidate_vto_copy_1 : 512 ≤ limits "candidate_vto_copy_1")  :
    ∃ a b, StageResult (model rest) limits original11.surfaceBody candidate11.surfaceBody written11 s t a b := by
  simpa only [widthOriginal11_exact,widthCandidate11_exact,written11] using
    pairedAt11 rest limits s t 512 (Nat.le_refl _) cap_vto_copy_1 cap_candidate_vto_copy_1

#axiomsClean pairedAt11

#axiomsClean pairedStage11
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
