import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest36
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written36 : RegionPair := ⟨"vdiv_3","candidate_vdiv_3",512⟩

attribute [local irreducible] runOriginal36 runCandidate36 in
theorem pairedAt36 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vmul_8 : 512 ≤ limits "vmul_8") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vmul_9 : 512 ≤ limits "candidate_vmul_9") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv_3 : 512 ≤ limits "vdiv_3") (cap_candidate_vdiv_3 : 512 ≤ limits "candidate_vdiv_3") (same0 : ∀ off, off < 512 → s.mem "vmul_8" off = t.mem "candidate_vmul_9" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal36 rows).surfaceBody (widthCandidate36 rows).surfaceBody
      ⟨"vdiv_3","candidate_vdiv_3",rows⟩ s t a b := by
  have leftSafe := safeOriginal36 rest rows s limits cap_vmul_8 cap_vadd fit (fit.trans cap_vdiv_3)
  have rightSafe := safeCandidate36 rest rows t limits cap_candidate_vmul_9 cap_candidate_vadd fit (fit.trans cap_candidate_vdiv_3)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal36 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate36 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vdiv_3" i=b.mem "candidate_vdiv_3" i
    rw [ha,hb]
    exact values36 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal36 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate36 rest rows t r i outside

theorem pairedStage36 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_8 : 512 ≤ limits "vmul_8") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vmul_9 : 512 ≤ limits "candidate_vmul_9") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv_3 : 512 ≤ limits "vdiv_3") (cap_candidate_vdiv_3 : 512 ≤ limits "candidate_vdiv_3") (same0 : ∀ off, off < 512 → s.mem "vmul_8" off = t.mem "candidate_vmul_9" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits original36.surfaceBody candidate36.surfaceBody written36 s t a b := by
  simpa only [widthOriginal36_exact,widthCandidate36_exact,written36] using
    pairedAt36 rest limits s t 512 (Nat.le_refl _) cap_vmul_8 cap_vadd cap_candidate_vmul_9 cap_candidate_vadd cap_vdiv_3 cap_candidate_vdiv_3 same0 same1

#axiomsClean pairedAt36

#axiomsClean pairedStage36
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
