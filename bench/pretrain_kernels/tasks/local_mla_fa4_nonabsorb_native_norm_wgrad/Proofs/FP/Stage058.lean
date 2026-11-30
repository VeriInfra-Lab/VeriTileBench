import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage058

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written58 : RegionPair := ⟨"vsub_2","candidate_vsub_2",128⟩

theorem pairedStage58 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_6 : 128 ≤ limits "vadd_6") (cap_candidate_vadd_6 : 128 ≤ limits "candidate_vadd_6") (cap_vsub_2 : 128 ≤ limits "vsub_2") (cap_candidate_vsub_2 : 128 ≤ limits "candidate_vsub_2") (same0 : ∀ i, i < 128 → s.mem "vadd_6" i = t.mem "candidate_vadd_6" i) :
    ∃ a b, StageResult (model rest) limits original58.surfaceBody candidate58.surfaceBody written58 s t a b := by
  have left : original58.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original58.surfaceBody := rfl
  have right : candidate58.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate58.surfaceBody := rfl
  have sameWrite : written58=VeriTile.Triton.FP.FA4NativeNorm.Forward.written58 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage58 rest limits s t cap_vadd_6 cap_candidate_vadd_6 cap_vsub_2 cap_candidate_vsub_2 same0

#axiomsClean pairedStage58
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
