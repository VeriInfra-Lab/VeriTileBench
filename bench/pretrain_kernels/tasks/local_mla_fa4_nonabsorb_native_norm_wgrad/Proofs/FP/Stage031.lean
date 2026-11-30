import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage031

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written31 : RegionPair := ⟨"vrsqrt_1","candidate_vrsqrt_1",256⟩

theorem pairedStage31 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_3 : 256 ≤ limits "vadd_3") (cap_candidate_vadd_3 : 256 ≤ limits "candidate_vadd_3") (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (same0 : ∀ i, i < 256 → s.mem "vadd_3" i = t.mem "candidate_vadd_3" i) :
    ∃ a b, StageResult (model rest) limits original31.surfaceBody candidate31.surfaceBody written31 s t a b := by
  have left : original31.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original31.surfaceBody := rfl
  have right : candidate31.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate31.surfaceBody := rfl
  have sameWrite : written31=VeriTile.Triton.FP.FA4NativeNorm.Forward.written31 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage31 rest limits s t cap_vadd_3 cap_candidate_vadd_3 cap_vrsqrt_1 cap_candidate_vrsqrt_1 same0

#axiomsClean pairedStage31
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
