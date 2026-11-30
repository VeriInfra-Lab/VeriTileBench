import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest37
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written37 : RegionPair := ⟨"vsum_6","candidate_vsum_7",32⟩

attribute [local irreducible] runOriginal37 runCandidate37 in
theorem pairedAt37 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32) (cap_vmul_9 : 512 ≤ limits "vmul_9") (cap_candidate_vmul_10 : 512 ≤ limits "candidate_vmul_10") (cap_vsum_6 : 32 ≤ limits "vsum_6") (cap_candidate_vsum_7 : 32 ≤ limits "candidate_vsum_7") (same0 : ∀ off, off < 512 → s.mem "vmul_9" off = t.mem "candidate_vmul_10" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal37 rows).surfaceBody (widthCandidate37 rows).surfaceBody
      ⟨"vsum_6","candidate_vsum_7",rows⟩ s t a b := by
  have leftSafe := safeOriginal37 rest rows s limits cap_vmul_9 fit (fit.trans cap_vsum_6)
  have rightSafe := safeCandidate37 rest rows t limits cap_candidate_vmul_10 fit (fit.trans cap_candidate_vsum_7)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal37 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate37 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_6" i=b.mem "candidate_vsum_7" i
    rw [ha,hb]
    exact values37 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal37 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate37 rest rows t r i outside

theorem pairedStage37 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_9 : 512 ≤ limits "vmul_9") (cap_candidate_vmul_10 : 512 ≤ limits "candidate_vmul_10") (cap_vsum_6 : 32 ≤ limits "vsum_6") (cap_candidate_vsum_7 : 32 ≤ limits "candidate_vsum_7") (same0 : ∀ off, off < 512 → s.mem "vmul_9" off = t.mem "candidate_vmul_10" off) :
    ∃ a b, StageResult (model rest) limits original37.surfaceBody candidate37.surfaceBody written37 s t a b := by
  simpa only [widthOriginal37_exact,widthCandidate37_exact,written37] using
    pairedAt37 rest limits s t 32 (Nat.le_refl _) cap_vmul_9 cap_candidate_vmul_10 cap_vsum_6 cap_candidate_vsum_7 same0

#axiomsClean pairedAt37

#axiomsClean pairedStage37
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
