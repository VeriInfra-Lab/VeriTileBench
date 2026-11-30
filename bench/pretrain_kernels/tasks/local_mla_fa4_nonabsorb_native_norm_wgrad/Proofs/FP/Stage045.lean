import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage045

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written45 : RegionPair := ⟨"vmul_17","candidate_vmul_17",8192⟩

theorem pairedStage45 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_17 : 8192 ≤ limits "vmul_17") (cap_candidate_vmul_17 : 8192 ≤ limits "candidate_vmul_17") (same0 : ∀ i, i < 81920 → s.mem "vmm_2" i = t.mem "candidate_vmm_2" i) :
    ∃ a b, StageResult (model rest) limits original45.surfaceBody candidate45.surfaceBody written45 s t a b := by
  have left : original45.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original45.surfaceBody := rfl
  have right : candidate45.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate45.surfaceBody := rfl
  have sameWrite : written45=VeriTile.Triton.FP.FA4NativeNorm.Forward.written45 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage45 rest limits s t cap_vmm_2 cap_candidate_vmm_2 cap_vmul_17 cap_candidate_vmul_17 same0

#axiomsClean pairedStage45
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
