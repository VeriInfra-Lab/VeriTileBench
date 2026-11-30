import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseRest23
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 28000000

def written23 : RegionPair := ⟨"vsum_5","candidate_vsum_6",1⟩

attribute [local irreducible] runOriginal23 runCandidate23 in
theorem pairedStage23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_1 : 16 ≤ limits "vmul_1") (cap_candidate_vmul_2 : 16 ≤ limits "candidate_vmul_2") (cap_vsum_5 : 1 ≤ limits "vsum_5") (cap_candidate_vsum_6 : 1 ≤ limits "candidate_vsum_6") (same0 : ∀ off, off < 16 → s.mem "vmul_1" off = t.mem "candidate_vmul_2" off) :
    ∃ a b, StageResult (model rest) limits original23.surfaceBody candidate23.surfaceBody
      written23 s t a b := by
  have leftSafe := safeOriginal23 rest s limits cap_vmul_1 cap_vsum_5
  have rightSafe := safeCandidate23 rest t limits cap_candidate_vmul_2 cap_candidate_vsum_6
  obtain ⟨a, exactA, ha⟩ := capture (runOriginal23 rest s) leftSafe
  obtain ⟨b, exactB, hb⟩ := capture (runCandidate23 rest t) rightSafe
  refine ⟨a,b,exactA,exactB,?_,?_,?_⟩
  · intro i inside
    change a.mem "vsum_5" i=b.mem "candidate_vsum_6" i
    rw [ha,hb]
    exact values23 rest s t same0 (⟨i,inside⟩ : Fin 1)
  · intro r i outside
    rw [ha]
    exact frameOriginal23 rest s r i outside
  · intro r i outside
    rw [hb]
    exact frameCandidate23 rest t r i outside

#axiomsClean pairedStage23
end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
