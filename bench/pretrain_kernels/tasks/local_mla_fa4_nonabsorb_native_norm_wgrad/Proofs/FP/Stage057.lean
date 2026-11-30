import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage057

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written57 : RegionPair := ⟨"vadd_6","candidate_vadd_6",128⟩

theorem pairedStage57 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_6 : 128 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 128 ≤ limits "candidate_vadd_6")  :
    ∃ a b, StageResult (model rest) limits original57.surfaceBody candidate57.surfaceBody written57 s t a b := by
  have left : original57.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original57.surfaceBody := rfl
  have right : candidate57.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate57.surfaceBody := rfl
  have sameWrite : written57=VeriTile.Triton.FP.FA4NativeNorm.Forward.written57 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage57 rest limits s t cap_vadd_6 cap_candidate_vadd_6

#axiomsClean pairedStage57
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
