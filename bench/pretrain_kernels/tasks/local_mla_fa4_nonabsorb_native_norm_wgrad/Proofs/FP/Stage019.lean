import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage019

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written19 : RegionPair := ⟨"vmean","candidate_vmean",256⟩

theorem pairedStage19 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vpow_1 : 65536 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 65536 ≤ limits "candidate_vpow_1") (cap_vmean : 256 ≤ limits "vmean") (cap_candidate_vmean : 256 ≤ limits "candidate_vmean") (same0 : ∀ i, i < 65536 → s.mem "vpow_1" i = t.mem "candidate_vpow_1" i) :
    ∃ a b, StageResult (model rest) limits original19.surfaceBody candidate19.surfaceBody written19 s t a b := by
  have left : original19.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original19.surfaceBody := rfl
  have right : candidate19.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate19.surfaceBody := rfl
  have sameWrite : written19=VeriTile.Triton.FP.FA4NativeNorm.Forward.written19 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage19 rest limits s t cap_vpow_1 cap_candidate_vpow_1 cap_vmean cap_candidate_vmean same0

#axiomsClean pairedStage19
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
