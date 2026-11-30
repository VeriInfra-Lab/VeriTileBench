import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix07
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written7 : RegionPair := ⟨"visnan","candidate_visnan",512⟩

attribute [local irreducible] runOriginal7 runCandidate7 in
theorem pairedAt7 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vdiv : 512 ≤ limits "vdiv") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (cap_visnan : 512 ≤ limits "visnan") (cap_candidate_visnan : 512 ≤ limits "candidate_visnan") (same0 : ∀ off, off < 512 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal7 rows).surfaceBody (widthCandidate7 rows).surfaceBody
      ⟨"visnan","candidate_visnan",rows⟩ s t a b := by
  have leftSafe := safeOriginal7 rest rows s limits cap_vdiv fit (fit.trans cap_visnan)
  have rightSafe := safeCandidate7 rest rows t limits cap_candidate_vdiv fit (fit.trans cap_candidate_visnan)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal7 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate7 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "visnan" i=b.mem "candidate_visnan" i
    rw [ha,hb]
    exact values7 rest rows s t fit same0 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal7 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate7 rest rows t r i outside

theorem pairedStage7 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vdiv : 512 ≤ limits "vdiv") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (cap_visnan : 512 ≤ limits "visnan") (cap_candidate_visnan : 512 ≤ limits "candidate_visnan") (same0 : ∀ off, off < 512 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) :
    ∃ a b, StageResult (model rest) limits original7.surfaceBody candidate7.surfaceBody written7 s t a b := by
  simpa only [widthOriginal7_exact,widthCandidate7_exact,written7] using
    pairedAt7 rest limits s t 512 (Nat.le_refl _) cap_vdiv cap_candidate_vdiv cap_visnan cap_candidate_visnan same0

#axiomsClean pairedAt7

#axiomsClean pairedStage7
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
