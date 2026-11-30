import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix08
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written8 : RegionPair := ⟨"vwhere","candidate_vwhere",512⟩

attribute [local irreducible] runOriginal8 runCandidate8 in
theorem pairedAt8 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_visnan : 512 ≤ limits "visnan") (cap_literal_nan : 1 ≤ limits "literal_nan") (cap_vdiv : 512 ≤ limits "vdiv") (cap_candidate_visnan : 512 ≤ limits "candidate_visnan") (cap_candidate_literal_nan : 1 ≤ limits "candidate_literal_nan") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (cap_vwhere : 512 ≤ limits "vwhere") (cap_candidate_vwhere : 512 ≤ limits "candidate_vwhere") (same0 : ∀ off, off < 512 → s.mem "visnan" off = t.mem "candidate_visnan" off) (same1 : ∀ off, off < 1 → s.mem "literal_nan" off = t.mem "candidate_literal_nan" off) (same2 : ∀ off, off < 512 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal8 rows).surfaceBody (widthCandidate8 rows).surfaceBody
      ⟨"vwhere","candidate_vwhere",rows⟩ s t a b := by
  have leftSafe := safeOriginal8 rest rows s limits cap_visnan cap_literal_nan cap_vdiv fit (fit.trans cap_vwhere)
  have rightSafe := safeCandidate8 rest rows t limits cap_candidate_visnan cap_candidate_literal_nan cap_candidate_vdiv fit (fit.trans cap_candidate_vwhere)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal8 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate8 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vwhere" i=b.mem "candidate_vwhere" i
    rw [ha,hb]
    exact values8 rest rows s t fit same0 same1 same2 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal8 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate8 rest rows t r i outside

theorem pairedStage8 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_visnan : 512 ≤ limits "visnan") (cap_literal_nan : 1 ≤ limits "literal_nan") (cap_vdiv : 512 ≤ limits "vdiv") (cap_candidate_visnan : 512 ≤ limits "candidate_visnan") (cap_candidate_literal_nan : 1 ≤ limits "candidate_literal_nan") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (cap_vwhere : 512 ≤ limits "vwhere") (cap_candidate_vwhere : 512 ≤ limits "candidate_vwhere") (same0 : ∀ off, off < 512 → s.mem "visnan" off = t.mem "candidate_visnan" off) (same1 : ∀ off, off < 1 → s.mem "literal_nan" off = t.mem "candidate_literal_nan" off) (same2 : ∀ off, off < 512 → s.mem "vdiv" off = t.mem "candidate_vdiv" off) :
    ∃ a b, StageResult (model rest) limits original8.surfaceBody candidate8.surfaceBody written8 s t a b := by
  simpa only [widthOriginal8_exact,widthCandidate8_exact,written8] using
    pairedAt8 rest limits s t 512 (Nat.le_refl _) cap_visnan cap_literal_nan cap_vdiv cap_candidate_visnan cap_candidate_literal_nan cap_candidate_vdiv cap_vwhere cap_candidate_vwhere same0 same1 same2

#axiomsClean pairedAt8

#axiomsClean pairedStage8
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
