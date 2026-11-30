import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage035

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written35 : RegionPair := ⟨"vmul_11","candidate_vmul_11",65536⟩

theorem pairedStage35 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_vmul_11 : 65536 ≤ limits "vmul_11") (cap_candidate_vmul_11 : 65536 ≤ limits "candidate_vmul_11") (same0 : ∀ i, i < 393216 → s.mem "vmm_1" i = t.mem "candidate_vmm_1" i) :
    ∃ a b, StageResult (model rest) limits original35.surfaceBody candidate35.surfaceBody written35 s t a b := by
  have left : original35.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original35.surfaceBody := rfl
  have right : candidate35.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate35.surfaceBody := rfl
  have sameWrite : written35=VeriTile.Triton.FP.FA4NativeNorm.Forward.written35 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage35 rest limits s t cap_vmm_1 cap_candidate_vmm_1 cap_vmul_11 cap_candidate_vmul_11 same0

#axiomsClean pairedStage35
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
