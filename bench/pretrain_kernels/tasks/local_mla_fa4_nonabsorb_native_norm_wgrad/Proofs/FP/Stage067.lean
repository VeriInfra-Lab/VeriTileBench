import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage067

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written67 : RegionPair := ⟨"vadd_7","candidate_vadd_7",128⟩

theorem pairedStage67 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_7 : 128 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 128 ≤ limits "candidate_vadd_7")  :
    ∃ a b, StageResult (model rest) limits original67.surfaceBody candidate67.surfaceBody written67 s t a b := by
  have left : original67.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original67.surfaceBody := rfl
  have right : candidate67.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate67.surfaceBody := rfl
  have sameWrite : written67=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written67 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage67 rest limits s t cap_vadd_7 cap_candidate_vadd_7

#axiomsClean pairedStage67
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
