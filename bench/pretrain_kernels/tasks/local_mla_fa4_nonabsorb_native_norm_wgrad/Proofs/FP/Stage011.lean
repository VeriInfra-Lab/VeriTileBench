import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage011

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written11 : RegionPair := ⟨"vto_copy_2","candidate_vto_copy_2",393216⟩

theorem pairedStage11 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_2 : 393216 ≤ limits "vmul_2") (cap_candidate_vmul_2 : 393216 ≤ limits "candidate_vmul_2") (cap_vto_copy_2 : 393216 ≤ limits "vto_copy_2") (cap_candidate_vto_copy_2 : 393216 ≤ limits "candidate_vto_copy_2") (same0 : ∀ i, i < 393216 → s.mem "vmul_2" i = t.mem "candidate_vmul_2" i) :
    ∃ a b, StageResult (model rest) limits original11.surfaceBody candidate11.surfaceBody written11 s t a b := by
  have left : original11.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original11.surfaceBody := rfl
  have right : candidate11.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate11.surfaceBody := rfl
  have sameWrite : written11=VeriTile.Triton.FP.FA4NativeNorm.Forward.written11 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage11 rest limits s t cap_vmul_2 cap_candidate_vmul_2 cap_vto_copy_2 cap_candidate_vto_copy_2 same0

#axiomsClean pairedStage11
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
