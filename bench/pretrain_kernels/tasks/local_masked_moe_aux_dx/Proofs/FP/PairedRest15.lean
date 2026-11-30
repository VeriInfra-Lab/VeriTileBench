import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest15
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written15 : RegionPair := ⟨"vbitwise_and","candidate_vmul",512⟩

attribute [local irreducible] runOriginal15 runCandidate15 in
theorem pairedAt15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vto_copy_2 : 512 ≤ limits "vto_copy_2") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vto_copy_2 : 512 ≤ limits "candidate_vto_copy_2") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (cap_vbitwise_and : 512 ≤ limits "vbitwise_and") (cap_candidate_vmul : 512 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 512 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off = t.mem "candidate_vbitwise_not" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal15 rows).surfaceBody (widthCandidate15 rows).surfaceBody
      ⟨"vbitwise_and","candidate_vmul",rows⟩ s t a b := by
  have leftSafe := safeOriginal15 rest rows s limits cap_vto_copy_2 cap_vbitwise_not fit (fit.trans cap_vbitwise_and)
  have rightSafe := safeCandidate15 rest rows t limits cap_candidate_vto_copy_2 cap_candidate_vbitwise_not fit (fit.trans cap_candidate_vmul)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal15 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate15 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vbitwise_and" i=b.mem "candidate_vmul" i
    rw [ha,hb]
    exact values15 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal15 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate15 rest rows t r i outside

theorem pairedStage15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_2 : 512 ≤ limits "vto_copy_2") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vto_copy_2 : 512 ≤ limits "candidate_vto_copy_2") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (cap_vbitwise_and : 512 ≤ limits "vbitwise_and") (cap_candidate_vmul : 512 ≤ limits "candidate_vmul") (same0 : ∀ off, off < 512 → s.mem "vto_copy_2" off = t.mem "candidate_vto_copy_2" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off = t.mem "candidate_vbitwise_not" off) :
    ∃ a b, StageResult (model rest) limits original15.surfaceBody candidate15.surfaceBody written15 s t a b := by
  simpa only [widthOriginal15_exact,widthCandidate15_exact,written15] using
    pairedAt15 rest limits s t 512 (Nat.le_refl _) cap_vto_copy_2 cap_vbitwise_not cap_candidate_vto_copy_2 cap_candidate_vbitwise_not cap_vbitwise_and cap_candidate_vmul same0 same1

#axiomsClean pairedAt15

#axiomsClean pairedStage15
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
