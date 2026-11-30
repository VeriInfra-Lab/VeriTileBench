import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest32
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written32 : RegionPair := ⟨"vdiv_1","candidate_vdiv_1",512⟩

attribute [local irreducible] runOriginal32 runCandidate32 in
theorem pairedAt32 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (rows : Nat) (fit : rows ≤ 512) (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv_1 : 512 ≤ limits "vdiv_1") (cap_candidate_vdiv_1 : 512 ≤ limits "candidate_vdiv_1") (same0 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits (widthOriginal32 rows).surfaceBody (widthCandidate32 rows).surfaceBody
      ⟨"vdiv_1","candidate_vdiv_1",rows⟩ s t a b := by
  have leftSafe := safeOriginal32 rest rows s limits cap_vsigmoid cap_vadd fit (fit.trans cap_vdiv_1)
  have rightSafe := safeCandidate32 rest rows t limits cap_candidate_vsigmoid cap_candidate_vadd fit (fit.trans cap_candidate_vdiv_1)
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal32 rest rows s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate32 rest rows t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vdiv_1" i=b.mem "candidate_vdiv_1" i
    rw [ha,hb]
    exact values32 rest rows s t fit same0 same1 (⟨i,inside⟩ : Fin rows)
  · intro r i outside
    rw [ha]
    exact frameOriginal32 rest rows s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate32 rest rows t r i outside

theorem pairedStage32 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsigmoid : 512 ≤ limits "vsigmoid") (cap_vadd : 32 ≤ limits "vadd") (cap_candidate_vsigmoid : 512 ≤ limits "candidate_vsigmoid") (cap_candidate_vadd : 32 ≤ limits "candidate_vadd") (cap_vdiv_1 : 512 ≤ limits "vdiv_1") (cap_candidate_vdiv_1 : 512 ≤ limits "candidate_vdiv_1") (same0 : ∀ off, off < 512 → s.mem "vsigmoid" off = t.mem "candidate_vsigmoid" off) (same1 : ∀ off, off < 32 → s.mem "vadd" off = t.mem "candidate_vadd" off) :
    ∃ a b, StageResult (model rest) limits original32.surfaceBody candidate32.surfaceBody written32 s t a b := by
  simpa only [widthOriginal32_exact,widthCandidate32_exact,written32] using
    pairedAt32 rest limits s t 512 (Nat.le_refl _) cap_vsigmoid cap_vadd cap_candidate_vsigmoid cap_candidate_vadd cap_vdiv_1 cap_candidate_vdiv_1 same0 same1

#axiomsClean pairedAt32

#axiomsClean pairedStage32
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
