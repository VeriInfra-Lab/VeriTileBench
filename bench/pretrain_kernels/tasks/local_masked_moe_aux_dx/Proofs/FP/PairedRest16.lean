import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest16
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written16 : RegionPair := ⟨"vmul","candidate_vmul_1",512⟩

attribute [local irreducible] runOriginal16 runCandidate16 in
theorem pairedAt16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vdiv : 512 ≤ limits "vdiv") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (cap_vmul : 512 ≤ limits "vmul") (cap_candidate_vmul_1 : 512 ≤ limits "candidate_vmul_1") (same0 : ∀ off, off < 512 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off = t.mem "candidate_vbitwise_not" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal16 rows).surfaceBody (widthCandidate16 rows).surfaceBody
      ⟨"vmul","candidate_vmul_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal16 rest rows s limits cap_vdiv cap_vbitwise_not fit (fit.trans cap_vmul)
  have rightSafe := safeCandidate16 rest rows t limits cap_candidate_vdiv cap_candidate_vbitwise_not fit (fit.trans cap_candidate_vmul_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal16 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate16 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vmul" i=b.mem "candidate_vmul_1" i
    rw [ha,hb]
    exact values16 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal16 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate16 rest rows t r i outside

theorem pairedStage16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vdiv : 512 ≤ limits "vdiv") (cap_vbitwise_not : 32 ≤ limits "vbitwise_not") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (cap_candidate_vbitwise_not : 32 ≤ limits "candidate_vbitwise_not") (cap_vmul : 512 ≤ limits "vmul") (cap_candidate_vmul_1 : 512 ≤ limits "candidate_vmul_1") (same0 : ∀ off, off < 512 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) (same1 : ∀ off, off < 32 → s.mem "vbitwise_not" off = t.mem "candidate_vbitwise_not" off) :
    ∃ a b, StageResult (model rest) limits original16.surfaceBody candidate16.surfaceBody written16 s t a b := by
  simpa only [widthOriginal16_exact,widthCandidate16_exact,written16] using
    pairedAt16 rest limits s t 512 (Nat.le_refl _) cap_vdiv cap_vbitwise_not cap_candidate_vdiv cap_candidate_vbitwise_not cap_vmul cap_candidate_vmul_1 same0 same1

#axiomsClean pairedAt16

#axiomsClean pairedStage16
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
