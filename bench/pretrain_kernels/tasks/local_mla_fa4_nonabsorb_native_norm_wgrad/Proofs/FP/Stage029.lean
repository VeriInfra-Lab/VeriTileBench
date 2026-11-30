import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage029

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written29 : RegionPair := ⟨"vmean_1","candidate_vmean_1",256⟩

theorem pairedStage29 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vpow_2 : 65536 ≤ limits "vpow_2") (cap_candidate_vpow_2 : 65536 ≤ limits "candidate_vpow_2") (cap_vmean_1 : 256 ≤ limits "vmean_1") (cap_candidate_vmean_1 : 256 ≤ limits "candidate_vmean_1") (same0 : ∀ i, i < 65536 → s.mem "vpow_2" i = t.mem "candidate_vpow_2" i) :
    ∃ a b, StageResult (model rest) limits original29.surfaceBody candidate29.surfaceBody written29 s t a b := by
  have left : original29.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original29.surfaceBody := rfl
  have right : candidate29.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate29.surfaceBody := rfl
  have sameWrite : written29=VeriTile.Triton.FP.FA4NativeNorm.Forward.written29 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage29 rest limits s t cap_vpow_2 cap_candidate_vpow_2 cap_vmean_1 cap_candidate_vmean_1 same0

#axiomsClean pairedStage29
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
