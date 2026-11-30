import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage018

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written18 : RegionPair := ⟨"vpow_1","candidate_vpow_1",65536⟩

theorem pairedStage18 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_16 : 65536 ≤ limits "vto_copy_16") (cap_candidate_vto_copy_16 : 65536 ≤ limits "candidate_vto_copy_16") (cap_vpow_1 : 65536 ≤ limits "vpow_1") (cap_candidate_vpow_1 : 65536 ≤ limits "candidate_vpow_1") (same0 : ∀ i, i < 65536 → s.mem "vto_copy_16" i = t.mem "candidate_vto_copy_16" i) :
    ∃ a b, StageResult (model rest) limits original18.surfaceBody candidate18.surfaceBody written18 s t a b := by
  have left : original18.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original18.surfaceBody := rfl
  have right : candidate18.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate18.surfaceBody := rfl
  have sameWrite : written18=VeriTile.Triton.FP.FA4NativeNorm.Forward.written18 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage18 rest limits s t cap_vto_copy_16 cap_candidate_vto_copy_16 cap_vpow_1 cap_candidate_vpow_1 same0

#axiomsClean pairedStage18
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
