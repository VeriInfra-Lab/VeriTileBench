import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage068

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written68 : RegionPair := ⟨"vsub_3","candidate_vsub_3",128⟩

theorem pairedStage68 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_7 : 128 ≤ limits "vadd_7") (cap_candidate_vadd_7 : 128 ≤ limits "candidate_vadd_7") (cap_vsub_3 : 128 ≤ limits "vsub_3") (cap_candidate_vsub_3 : 128 ≤ limits "candidate_vsub_3") (same0 : ∀ i, i < 128 → s.mem "vadd_7" i = t.mem "candidate_vadd_7" i) :
    ∃ a b, StageResult (model rest) limits original68.surfaceBody candidate68.surfaceBody written68 s t a b := by
  have left : original68.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original68.surfaceBody := rfl
  have right : candidate68.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate68.surfaceBody := rfl
  have sameWrite : written68=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written68 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage68 rest limits s t cap_vadd_7 cap_candidate_vadd_7 cap_vsub_3 cap_candidate_vsub_3 same0

#axiomsClean pairedStage68
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
