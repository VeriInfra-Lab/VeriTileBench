import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest34
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written34 : RegionPair := ⟨"vneg","candidate_vneg",512⟩

attribute [local irreducible] runOriginal34 runCandidate34 in
theorem pairedAt34 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vmul_8 : 512 ≤ limits "vmul_8") (cap_candidate_vmul_9 : 512 ≤ limits "candidate_vmul_9") (cap_vneg : 512 ≤ limits "vneg") (cap_candidate_vneg : 512 ≤ limits "candidate_vneg") (same0 : ∀ off, off < 512 → s.mem "vmul_8" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal34 rows).surfaceBody (widthCandidate34 rows).surfaceBody
      ⟨"vneg","candidate_vneg",rows⟩ s t a b := by
  have leftSafe := safeOriginal34 rest rows s limits cap_vmul_8 fit (fit.trans cap_vneg)
  have rightSafe := safeCandidate34 rest rows t limits cap_candidate_vmul_9 fit (fit.trans cap_candidate_vneg)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal34 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate34 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vneg" i=b.mem "candidate_vneg" i
    rw [ha,hb]
    exact values34 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal34 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate34 rest rows t r i outside

theorem pairedStage34 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_8 : 512 ≤ limits "vmul_8") (cap_candidate_vmul_9 : 512 ≤ limits "candidate_vmul_9") (cap_vneg : 512 ≤ limits "vneg") (cap_candidate_vneg : 512 ≤ limits "candidate_vneg") (same0 : ∀ off, off < 512 → s.mem "vmul_8" off = t.mem "candidate_vmul_9" off) :
    ∃ a b, StageResult (model rest) limits original34.surfaceBody candidate34.surfaceBody written34 s t a b := by
  simpa only [widthOriginal34_exact,widthCandidate34_exact,written34] using
    pairedAt34 rest limits s t 512 (Nat.le_refl _) cap_vmul_8 cap_candidate_vmul_9 cap_vneg cap_candidate_vneg same0

#axiomsClean pairedAt34

#axiomsClean pairedStage34
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
