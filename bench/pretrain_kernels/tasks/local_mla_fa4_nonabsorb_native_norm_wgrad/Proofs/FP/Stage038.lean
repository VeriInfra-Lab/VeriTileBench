import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage038

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written38 : RegionPair := ⟨"vmul_13","candidate_vmul_13",65536⟩

theorem pairedStage38 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_vmul_13 : 65536 ≤ limits "vmul_13") (cap_candidate_vmul_13 : 65536 ≤ limits "candidate_vmul_13") (same0 : ∀ i, i < 393216 → s.mem "vmm_1" i = t.mem "candidate_vmm_1" i) :
    ∃ a b, StageResult (model rest) limits original38.surfaceBody candidate38.surfaceBody written38 s t a b := by
  have left : original38.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original38.surfaceBody := rfl
  have right : candidate38.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate38.surfaceBody := rfl
  have sameWrite : written38=VeriTile.Triton.FP.FA4NativeNorm.Forward.written38 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage38 rest limits s t cap_vmm_1 cap_candidate_vmm_1 cap_vmul_13 cap_candidate_vmul_13 same0

#axiomsClean pairedStage38
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
