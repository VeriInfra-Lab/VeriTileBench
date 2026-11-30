import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest35
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written35 : RegionPair := ⟨"vmul_9","candidate_vmul_10",512⟩

attribute [local irreducible] runOriginal35 runCandidate35 in
theorem pairedAt35 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vneg : 512 ≤ limits "vneg") (cap_vdiv_2 : 512 ≤ limits "vdiv_2") (cap_candidate_vneg : 512 ≤ limits "candidate_vneg") (cap_candidate_vdiv_2 : 512 ≤ limits "candidate_vdiv_2") (cap_vmul_9 : 512 ≤ limits "vmul_9") (cap_candidate_vmul_10 : 512 ≤ limits "candidate_vmul_10") (same0 : ∀ off, off < 512 → s.mem "vneg" off = t.mem "candidate_vneg" off) (same1 : ∀ off, off < 512 → s.mem "vdiv_2" off = t.mem "candidate_vdiv_2" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal35 rows).surfaceBody (widthCandidate35 rows).surfaceBody
      ⟨"vmul_9","candidate_vmul_10",rows⟩ s t a b := by
  have leftSafe := safeOriginal35 rest rows s limits cap_vneg cap_vdiv_2 fit (fit.trans cap_vmul_9)
  have rightSafe := safeCandidate35 rest rows t limits cap_candidate_vneg cap_candidate_vdiv_2 fit (fit.trans cap_candidate_vmul_10)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal35 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate35 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul_9" i=b.mem "candidate_vmul_10" i
    rw [ha,hb]
    exact values35 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal35 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate35 rest rows t r i outside

theorem pairedStage35 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vneg : 512 ≤ limits "vneg") (cap_vdiv_2 : 512 ≤ limits "vdiv_2") (cap_candidate_vneg : 512 ≤ limits "candidate_vneg") (cap_candidate_vdiv_2 : 512 ≤ limits "candidate_vdiv_2") (cap_vmul_9 : 512 ≤ limits "vmul_9") (cap_candidate_vmul_10 : 512 ≤ limits "candidate_vmul_10") (same0 : ∀ off, off < 512 → s.mem "vneg" off = t.mem "candidate_vneg" off) (same1 : ∀ off, off < 512 → s.mem "vdiv_2" off = t.mem "candidate_vdiv_2" off) :
    ∃ a b, StageResult (model rest) limits original35.surfaceBody candidate35.surfaceBody written35 s t a b := by
  simpa only [widthOriginal35_exact,widthCandidate35_exact,written35] using
    pairedAt35 rest limits s t 512 (Nat.le_refl _) cap_vneg cap_vdiv_2 cap_candidate_vneg cap_candidate_vdiv_2 cap_vmul_9 cap_candidate_vmul_10 same0 same1

#axiomsClean pairedAt35

#axiomsClean pairedStage35
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
