import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest21
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written21 : RegionPair := ⟨"vsum_4","candidate_vsum_5",16⟩

attribute [local irreducible] runOriginal21 runCandidate21 in
theorem pairedAt21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 16) (cap_vmul : 512 ≤ limits "vmul") (cap_candidate_vmul_1 : 512 ≤ limits "candidate_vmul_1") (cap_vsum_4 : 16 ≤ limits "vsum_4") (cap_candidate_vsum_5 : 16 ≤ limits "candidate_vsum_5") (same0 : ∀ off, off < 512 → s.mem "vmul" off = t.mem "candidate_vmul_1" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal21 rows).surfaceBody (widthCandidate21 rows).surfaceBody
      ⟨"vsum_4","candidate_vsum_5",rows⟩ s t a b := by
  have leftSafe := safeOriginal21 rest rows s limits cap_vmul fit (fit.trans cap_vsum_4)
  have rightSafe := safeCandidate21 rest rows t limits cap_candidate_vmul_1 fit (fit.trans cap_candidate_vsum_5)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal21 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate21 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_4" i=b.mem "candidate_vsum_5" i
    rw [ha,hb]
    exact values21 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal21 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate21 rest rows t r i outside

theorem pairedStage21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul : 512 ≤ limits "vmul") (cap_candidate_vmul_1 : 512 ≤ limits "candidate_vmul_1") (cap_vsum_4 : 16 ≤ limits "vsum_4") (cap_candidate_vsum_5 : 16 ≤ limits "candidate_vsum_5") (same0 : ∀ off, off < 512 → s.mem "vmul" off = t.mem "candidate_vmul_1" off) :
    ∃ a b, StageResult (model rest) limits original21.surfaceBody candidate21.surfaceBody written21 s t a b := by
  simpa only [widthOriginal21_exact,widthCandidate21_exact,written21] using
    pairedAt21 rest limits s t 16 (Nat.le_refl _) cap_vmul cap_candidate_vmul_1 cap_vsum_4 cap_candidate_vsum_5 same0

#axiomsClean pairedAt21

#axiomsClean pairedStage21
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
