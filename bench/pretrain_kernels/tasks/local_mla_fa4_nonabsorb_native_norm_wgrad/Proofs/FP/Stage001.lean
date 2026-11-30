import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage001

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written1 : RegionPair := ⟨"vmul_1","candidate_vmul_1",256⟩

theorem pairedStage1 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter1 : 256 ≤ limits "parameter1") (cap_vmul_1 : 256 ≤ limits "vmul_1") (cap_candidate_vmul_1 : 256 ≤ limits "candidate_vmul_1") (same0 : ∀ i, i < 256 → s.mem "parameter1" i = t.mem "parameter1" i) :
    ∃ a b, StageResult (model rest) limits original1.surfaceBody candidate1.surfaceBody written1 s t a b := by
  have left : original1.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original1.surfaceBody := rfl
  have right : candidate1.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate1.surfaceBody := rfl
  have sameWrite : written1=VeriTile.Triton.FP.FA4NativeNorm.Forward.written1 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage1 rest limits s t cap_parameter1 cap_vmul_1 cap_candidate_vmul_1 same0

#axiomsClean pairedStage1
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
