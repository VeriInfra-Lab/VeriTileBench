import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage069

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written69 : RegionPair := ⟨"vgt_1","candidate_vgt_1",16384⟩

theorem pairedStage69 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub_3 : 128 ≤ limits "vsub_3") (cap_candidate_vsub_3 : 128 ≤ limits "candidate_vsub_3") (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (same0 : ∀ i, i < 128 → s.mem "vsub_3" i = t.mem "candidate_vsub_3" i) :
    ∃ a b, StageResult (model rest) limits original69.surfaceBody candidate69.surfaceBody written69 s t a b := by
  have left : original69.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original69.surfaceBody := rfl
  have right : candidate69.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate69.surfaceBody := rfl
  have sameWrite : written69=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written69 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage69 rest limits s t cap_vsub_3 cap_candidate_vsub_3 cap_vgt_1 cap_candidate_vgt_1 same0

#axiomsClean pairedStage69
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
