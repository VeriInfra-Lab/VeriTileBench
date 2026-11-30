import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage015

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written15 : RegionPair := ⟨"vto_copy_6","candidate_vto_copy_6",524288⟩

theorem pairedStage15 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_6 : 524288 ≤ limits "vmul_6") (cap_candidate_vmul_6 : 524288 ≤ limits "candidate_vmul_6") (cap_vto_copy_6 : 524288 ≤ limits "vto_copy_6") (cap_candidate_vto_copy_6 : 524288 ≤ limits "candidate_vto_copy_6") (same0 : ∀ i, i < 524288 → s.mem "vmul_6" i = t.mem "candidate_vmul_6" i) :
    ∃ a b, StageResult (model rest) limits original15.surfaceBody candidate15.surfaceBody written15 s t a b := by
  have left : original15.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original15.surfaceBody := rfl
  have right : candidate15.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate15.surfaceBody := rfl
  have sameWrite : written15=VeriTile.Triton.FP.FA4NativeNorm.Forward.written15 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage15 rest limits s t cap_vmul_6 cap_candidate_vmul_6 cap_vto_copy_6 cap_candidate_vto_copy_6 same0

#axiomsClean pairedStage15
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
