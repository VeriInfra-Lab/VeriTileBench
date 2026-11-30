import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage014

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written14 : RegionPair := ⟨"vto_copy_5","candidate_vto_copy_5",524288⟩

theorem pairedStage14 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_5 : 524288 ≤ limits "vmul_5") (cap_candidate_vmul_5 : 524288 ≤ limits "candidate_vmul_5") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (same0 : ∀ i, i < 524288 → s.mem "vmul_5" i = t.mem "candidate_vmul_5" i) :
    ∃ a b, StageResult (model rest) limits original14.surfaceBody candidate14.surfaceBody written14 s t a b := by
  have left : original14.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original14.surfaceBody := rfl
  have right : candidate14.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate14.surfaceBody := rfl
  have sameWrite : written14=VeriTile.Triton.FP.FA4NativeNorm.Forward.written14 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage14 rest limits s t cap_vmul_5 cap_candidate_vmul_5 cap_vto_copy_5 cap_candidate_vto_copy_5 same0

#axiomsClean pairedStage14
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
