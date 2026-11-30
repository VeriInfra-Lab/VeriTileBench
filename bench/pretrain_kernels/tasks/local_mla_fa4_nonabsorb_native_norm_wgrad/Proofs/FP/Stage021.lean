import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage021

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written21 : RegionPair := ⟨"vrsqrt","candidate_vrsqrt",256⟩

theorem pairedStage21 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_2 : 256 ≤ limits "vadd_2") (cap_candidate_vadd_2 : 256 ≤ limits "candidate_vadd_2") (cap_vrsqrt : 256 ≤ limits "vrsqrt") (cap_candidate_vrsqrt : 256 ≤ limits "candidate_vrsqrt") (same0 : ∀ i, i < 256 → s.mem "vadd_2" i = t.mem "candidate_vadd_2" i) :
    ∃ a b, StageResult (model rest) limits original21.surfaceBody candidate21.surfaceBody written21 s t a b := by
  have left : original21.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original21.surfaceBody := rfl
  have right : candidate21.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate21.surfaceBody := rfl
  have sameWrite : written21=VeriTile.Triton.FP.FA4NativeNorm.Forward.written21 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage21 rest limits s t cap_vadd_2 cap_candidate_vadd_2 cap_vrsqrt cap_candidate_vrsqrt same0

#axiomsClean pairedStage21
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
