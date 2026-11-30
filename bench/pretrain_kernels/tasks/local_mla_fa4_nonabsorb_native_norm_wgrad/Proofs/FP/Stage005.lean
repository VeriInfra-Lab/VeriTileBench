import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage005

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written5 : RegionPair := ⟨"vmul_4","candidate_vmul_4",256⟩

theorem pairedStage5 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter4 : 256 ≤ limits "parameter4") (cap_vmul_4 : 256 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 256 ≤ limits "candidate_vmul_4") (same0 : ∀ i, i < 256 → s.mem "parameter4" i = t.mem "parameter4" i) :
    ∃ a b, StageResult (model rest) limits original5.surfaceBody candidate5.surfaceBody written5 s t a b := by
  have left : original5.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original5.surfaceBody := rfl
  have right : candidate5.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate5.surfaceBody := rfl
  have sameWrite : written5=VeriTile.Triton.FP.FA4NativeNorm.Forward.written5 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage5 rest limits s t cap_parameter4 cap_vmul_4 cap_candidate_vmul_4 same0

#axiomsClean pairedStage5
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
