import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix01
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written1 : RegionPair := ⟨"vge","candidate_vge",32⟩

attribute [local irreducible] runOriginal1 runCandidate1 in
theorem pairedAt1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 32) (cap_constantf1ebabb642 : 4 ≤ limits "constantf1ebabb642") (cap_vge : 32 ≤ limits "vge") (cap_candidate_vge : 32 ≤ limits "candidate_vge") (same0 : ∀ off, off < 4 → s.mem "constantf1ebabb642" off = t.mem "constantf1ebabb642" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal1 rows).surfaceBody (widthCandidate1 rows).surfaceBody
      ⟨"vge","candidate_vge",rows⟩ s t a b := by
  have leftSafe := safeOriginal1 rest rows s limits cap_constantf1ebabb642 fit (fit.trans cap_vge)
  have rightSafe := safeCandidate1 rest rows t limits cap_constantf1ebabb642 fit (fit.trans cap_candidate_vge)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal1 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate1 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vge" i=b.mem "candidate_vge" i
    rw [ha,hb]
    exact values1 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal1 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate1 rest rows t r i outside

theorem pairedStage1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_constantf1ebabb642 : 4 ≤ limits "constantf1ebabb642") (cap_vge : 32 ≤ limits "vge") (cap_candidate_vge : 32 ≤ limits "candidate_vge") (same0 : ∀ off, off < 4 → s.mem "constantf1ebabb642" off = t.mem "constantf1ebabb642" off) :
    ∃ a b, StageResult (model rest) limits original1.surfaceBody candidate1.surfaceBody written1 s t a b := by
  simpa only [widthOriginal1_exact,widthCandidate1_exact,written1] using
    pairedAt1 rest limits s t 32 (Nat.le_refl _) cap_constantf1ebabb642 cap_vge cap_candidate_vge same0

#axiomsClean pairedAt1

#axiomsClean pairedStage1
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
