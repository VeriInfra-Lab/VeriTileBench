import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix06
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written6 : RegionPair := ⟨"vdiv","candidate_vdiv",512⟩

attribute [local irreducible] runOriginal6 runCandidate6 in
theorem pairedAt6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv : 512 ≤ limits "vdiv") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (same0 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal6 rows).surfaceBody (widthCandidate6 rows).surfaceBody
      ⟨"vdiv","candidate_vdiv",rows⟩ s t a b := by
  have leftSafe := safeOriginal6 rest rows s limits cap_vsigmoid cap_vadd fit (fit.trans cap_vdiv)
  have rightSafe := safeCandidate6 rest rows t limits cap_candidate_vsigmoid cap_candidate_vadd fit (fit.trans cap_candidate_vdiv)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal6 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate6 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vdiv" i=b.mem "candidate_vdiv" i
    rw [ha,hb]
    exact values6 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal6 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate6 rest rows t r i outside

theorem pairedStage6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv : 512 ≤ limits "vdiv") (cap_candidate_vdiv : 512 ≤ limits "candidate_vdiv") (same0 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits original6.surfaceBody candidate6.surfaceBody written6 s t a b := by
  simpa only [widthOriginal6_exact,widthCandidate6_exact,written6] using
    pairedAt6 rest limits s t 512 (Nat.le_refl _) cap_vsigmoid cap_vadd cap_candidate_vsigmoid cap_candidate_vadd cap_vdiv cap_candidate_vdiv same0 same1

#axiomsClean pairedAt6

#axiomsClean pairedStage6
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
