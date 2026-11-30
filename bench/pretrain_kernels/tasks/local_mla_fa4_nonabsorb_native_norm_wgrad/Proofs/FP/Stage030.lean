import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage030

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written30 : RegionPair := ⟨"vadd_3","candidate_vadd_3",256⟩

theorem pairedStage30 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmean_1 : 256 ≤ limits "vmean_1") (cap_candidate_vmean_1 : 256 ≤ limits "candidate_vmean_1") (cap_vadd_3 : 256 ≤ limits "vadd_3") (cap_candidate_vadd_3 : 256 ≤ limits "candidate_vadd_3") (same0 : ∀ i, i < 256 → s.mem "vmean_1" i = t.mem "candidate_vmean_1" i) :
    ∃ a b, StageResult (model rest) limits original30.surfaceBody candidate30.surfaceBody written30 s t a b := by
  have left : original30.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original30.surfaceBody := rfl
  have right : candidate30.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate30.surfaceBody := rfl
  have sameWrite : written30=VeriTile.Triton.FP.FA4NativeNorm.Forward.written30 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage30 rest limits s t cap_vmean_1 cap_candidate_vmean_1 cap_vadd_3 cap_candidate_vadd_3 same0

#axiomsClean pairedStage30
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
