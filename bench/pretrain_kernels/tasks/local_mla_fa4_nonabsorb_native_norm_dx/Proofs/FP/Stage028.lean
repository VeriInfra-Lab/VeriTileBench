import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage028

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written28 : RegionPair := ⟨"vpow_2","candidate_vpow_2",65536⟩

theorem pairedStage28 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (cap_vpow_2 : 65536 ≤ limits "vpow_2") (cap_candidate_vpow_2 : 65536 ≤ limits "candidate_vpow_2") (same0 : ∀ i, i < 65536 → s.mem "vto_copy_18" i = t.mem "candidate_vto_copy_18" i) :
    ∃ a b, StageResult (model rest) limits original28.surfaceBody candidate28.surfaceBody written28 s t a b := by
  have left : original28.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original28.surfaceBody := rfl
  have right : candidate28.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate28.surfaceBody := rfl
  have sameWrite : written28=VeriTile.Triton.FP.FA4NativeNorm.Forward.written28 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage28 rest limits s t cap_vto_copy_18 cap_candidate_vto_copy_18 cap_vpow_2 cap_candidate_vpow_2 same0

#axiomsClean pairedStage28
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
