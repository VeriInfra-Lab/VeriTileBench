import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage036

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written36 : RegionPair := ⟨"vmul_12","candidate_vmul_12",65536⟩

theorem pairedStage36 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_vmul_12 : 65536 ≤ limits "vmul_12") (cap_candidate_vmul_12 : 65536 ≤ limits "candidate_vmul_12") (same0 : ∀ i, i < 393216 → s.mem "vmm_1" i = t.mem "candidate_vmm_1" i) :
    ∃ a b, StageResult (model rest) limits original36.surfaceBody candidate36.surfaceBody written36 s t a b := by
  have left : original36.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original36.surfaceBody := rfl
  have right : candidate36.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate36.surfaceBody := rfl
  have sameWrite : written36=VeriTile.Triton.FP.FA4NativeNorm.Forward.written36 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage36 rest limits s t cap_vmm_1 cap_candidate_vmm_1 cap_vmul_12 cap_candidate_vmul_12 same0

#axiomsClean pairedStage36
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
