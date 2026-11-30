import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage008

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written8 : RegionPair := ⟨"vmul_6","candidate_vmul_6",524288⟩

theorem pairedStage8 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter6 : 524288 ≤ limits "parameter6") (cap_vmul_6 : 524288 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 524288 ≤ limits "candidate_vmul_6") (same0 : ∀ i, i < 524288 → s.mem "parameter6" i = t.mem "parameter6" i) :
    ∃ a b, StageResult (model rest) limits original8.surfaceBody candidate8.surfaceBody written8 s t a b := by
  have left : original8.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original8.surfaceBody := rfl
  have right : candidate8.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate8.surfaceBody := rfl
  have sameWrite : written8=VeriTile.Triton.FP.FA4NativeNorm.Forward.written8 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage8 rest limits s t cap_parameter6 cap_vmul_6 cap_candidate_vmul_6 same0

#axiomsClean pairedStage8
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
