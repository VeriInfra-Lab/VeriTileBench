import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest13
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written13 : RegionPair := ⟨"vto_copy_2","candidate_vto_copy_2",512⟩

attribute [local irreducible] runOriginal13 runCandidate13 in
theorem pairedAt13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vscatter : 512 ≤ limits "vscatter") (cap_candidate_vscatter : 512 ≤ limits "candidate_vscatter") (cap_vto_copy_2 : 512 ≤ limits "vto_copy_2") (cap_candidate_vto_copy_2 : 512 ≤ limits "candidate_vto_copy_2") (same0 : ∀ off, off < 512 → s.mem "vscatter" off = t.mem "candidate_vscatter" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal13 rows).surfaceBody (widthCandidate13 rows).surfaceBody
      ⟨"vto_copy_2","candidate_vto_copy_2",rows⟩ s t a b := by
  have leftSafe := safeOriginal13 rest rows s limits cap_vscatter fit (fit.trans cap_vto_copy_2)
  have rightSafe := safeCandidate13 rest rows t limits cap_candidate_vscatter fit (fit.trans cap_candidate_vto_copy_2)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal13 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate13 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vto_copy_2" i=b.mem "candidate_vto_copy_2" i
    rw [ha,hb]
    exact values13 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal13 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate13 rest rows t r i outside

theorem pairedStage13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vscatter : 512 ≤ limits "vscatter") (cap_candidate_vscatter : 512 ≤ limits "candidate_vscatter") (cap_vto_copy_2 : 512 ≤ limits "vto_copy_2") (cap_candidate_vto_copy_2 : 512 ≤ limits "candidate_vto_copy_2") (same0 : ∀ off, off < 512 → s.mem "vscatter" off = t.mem "candidate_vscatter" off) :
    ∃ a b, StageResult (model rest) limits original13.surfaceBody candidate13.surfaceBody written13 s t a b := by
  simpa only [widthOriginal13_exact,widthCandidate13_exact,written13] using
    pairedAt13 rest limits s t 512 (Nat.le_refl _) cap_vscatter cap_candidate_vscatter cap_vto_copy_2 cap_candidate_vto_copy_2 same0

#axiomsClean pairedAt13

#axiomsClean pairedStage13
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
