import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage010

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written10 : RegionPair := ⟨"vto_copy_1","candidate_vto_copy_1",256⟩

theorem pairedStage10 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd : 256 ≤ limits "vadd") (cap_candidate_vadd : 256 ≤ limits "candidate_vadd") (cap_vto_copy_1 : 256 ≤ limits "vto_copy_1") (cap_candidate_vto_copy_1 : 256 ≤ limits "candidate_vto_copy_1") (same0 : ∀ i, i < 256 → s.mem "vadd" i = t.mem "candidate_vadd" i) :
    ∃ a b, StageResult (model rest) limits original10.surfaceBody candidate10.surfaceBody written10 s t a b := by
  have left : original10.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original10.surfaceBody := rfl
  have right : candidate10.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate10.surfaceBody := rfl
  have sameWrite : written10=VeriTile.Triton.FP.FA4NativeNorm.Forward.written10 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage10 rest limits s t cap_vadd cap_candidate_vadd cap_vto_copy_1 cap_candidate_vto_copy_1 same0

#axiomsClean pairedStage10
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
