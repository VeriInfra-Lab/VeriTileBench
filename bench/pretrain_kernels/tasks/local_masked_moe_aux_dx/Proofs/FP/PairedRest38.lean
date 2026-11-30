import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest38
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written38 : RegionPair := ⟨"vadd_1","candidate_vadd_1",512⟩

attribute [local irreducible] runOriginal38 runCandidate38 in
theorem pairedAt38 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vdiv_3 : 512 ≤ limits "vdiv_3") (cap_vsum_6 : 32 ≤ limits "vsum_6") (cap_candidate_vdiv_3 : 512 ≤ limits "candidate_vdiv_3") (cap_candidate_vsum_7 : 32 ≤ limits "candidate_vsum_7") (cap_vadd_1 : 512 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 512 ≤ limits "candidate_vadd_1") (same0 : ∀ off, off < 512 → s.mem "vdiv_3" off = t.mem "candidate_vdiv_3" off) (same1 : ∀ off, off < 32 → s.mem "vsum_6" off = t.mem "candidate_vsum_7" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal38 rows).surfaceBody (widthCandidate38 rows).surfaceBody
      ⟨"vadd_1","candidate_vadd_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal38 rest rows s limits cap_vdiv_3 cap_vsum_6 fit (fit.trans cap_vadd_1)
  have rightSafe := safeCandidate38 rest rows t limits cap_candidate_vdiv_3 cap_candidate_vsum_7 fit (fit.trans cap_candidate_vadd_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal38 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate38 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vadd_1" i=b.mem "candidate_vadd_1" i
    rw [ha,hb]
    exact values38 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal38 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate38 rest rows t r i outside

theorem pairedStage38 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vdiv_3 : 512 ≤ limits "vdiv_3") (cap_vsum_6 : 32 ≤ limits "vsum_6") (cap_candidate_vdiv_3 : 512 ≤ limits "candidate_vdiv_3") (cap_candidate_vsum_7 : 32 ≤ limits "candidate_vsum_7") (cap_vadd_1 : 512 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 512 ≤ limits "candidate_vadd_1") (same0 : ∀ off, off < 512 → s.mem "vdiv_3" off = t.mem "candidate_vdiv_3" off) (same1 : ∀ off, off < 32 → s.mem "vsum_6" off = t.mem "candidate_vsum_7" off) :
    ∃ a b, StageResult (model rest) limits original38.surfaceBody candidate38.surfaceBody written38 s t a b := by
  simpa only [widthOriginal38_exact,widthCandidate38_exact,written38] using
    pairedAt38 rest limits s t 512 (Nat.le_refl _) cap_vdiv_3 cap_vsum_6 cap_candidate_vdiv_3 cap_candidate_vsum_7 cap_vadd_1 cap_candidate_vadd_1 same0 same1

#axiomsClean pairedAt38

#axiomsClean pairedStage38
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
