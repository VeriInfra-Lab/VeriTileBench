import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage012

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written12 : RegionPair := ⟨"vto_copy_3","candidate_vto_copy_3",163840⟩

theorem pairedStage12 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_3 : 163840 ≤ limits "vmul_3") (cap_candidate_vmul_3 : 163840 ≤ limits "candidate_vmul_3") (cap_vto_copy_3 : 163840 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 163840 ≤ limits "candidate_vto_copy_3") (same0 : ∀ i, i < 163840 → s.mem "vmul_3" i = t.mem "candidate_vmul_3" i) :
    ∃ a b, StageResult (model rest) limits original12.surfaceBody candidate12.surfaceBody written12 s t a b := by
  have left : original12.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original12.surfaceBody := rfl
  have right : candidate12.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate12.surfaceBody := rfl
  have sameWrite : written12=VeriTile.Triton.FP.FA4NativeNorm.Forward.written12 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage12 rest limits s t cap_vmul_3 cap_candidate_vmul_3 cap_vto_copy_3 cap_candidate_vto_copy_3 same0

#axiomsClean pairedStage12
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
