import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest33
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written33 : RegionPair := ⟨"vdiv_2","candidate_vdiv_2",512⟩

attribute [local irreducible] runOriginal33 runCandidate33 in
theorem pairedAt33 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vdiv_1 : 512 ≤ limits "vdiv_1") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vdiv_1 : 512 ≤ limits "candidate_vdiv_1") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv_2 : 512 ≤ limits "vdiv_2") (cap_candidate_vdiv_2 : 512 ≤ limits "candidate_vdiv_2") (same0 : ∀ off, off < 512 → s.mem "vdiv_1" off = t.mem "candidate_vdiv_1" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal33 rows).surfaceBody (widthCandidate33 rows).surfaceBody
      ⟨"vdiv_2","candidate_vdiv_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal33 rest rows s limits cap_vdiv_1 cap_vadd fit (fit.trans cap_vdiv_2)
  have rightSafe := safeCandidate33 rest rows t limits cap_candidate_vdiv_1 cap_candidate_vadd fit (fit.trans cap_candidate_vdiv_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal33 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate33 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vdiv_2" i=b.mem "candidate_vdiv_2" i
    rw [ha,hb]
    exact values33 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal33 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate33 rest rows t r i outside

theorem pairedStage33 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vdiv_1 : 512 ≤ limits "vdiv_1") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vdiv_1 : 512 ≤ limits "candidate_vdiv_1") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv_2 : 512 ≤ limits "vdiv_2") (cap_candidate_vdiv_2 : 512 ≤ limits "candidate_vdiv_2") (same0 : ∀ off, off < 512 → s.mem "vdiv_1" off = t.mem "candidate_vdiv_1" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits original33.surfaceBody candidate33.surfaceBody written33 s t a b := by
  simpa only [widthOriginal33_exact,widthCandidate33_exact,written33] using
    pairedAt33 rest limits s t 512 (Nat.le_refl _) cap_vdiv_1 cap_vadd cap_candidate_vdiv_1 cap_candidate_vadd cap_vdiv_2 cap_candidate_vdiv_2 same0 same1

#axiomsClean pairedAt33

#axiomsClean pairedStage33
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
