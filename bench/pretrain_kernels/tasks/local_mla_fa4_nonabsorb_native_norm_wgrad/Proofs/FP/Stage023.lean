import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage023

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written23 : RegionPair := ⟨"vmul_8","candidate_vmul_8",65536⟩

theorem pairedStage23 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_1 : 256 ≤ limits "vto_copy_1") (cap_vmul_7 : 65536 ≤ limits "vmul_7") (cap_candidate_vmul_7 : 65536 ≤ limits "candidate_vmul_7") (cap_candidate_vto_copy_1 : 256 ≤ limits "candidate_vto_copy_1") (cap_vmul_8 : 65536 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 65536 ≤ limits "candidate_vmul_8") (same0 : ∀ i, i < 256 → s.mem "vto_copy_1" i = t.mem "candidate_vto_copy_1" i) (same1 : ∀ i, i < 65536 → s.mem "vmul_7" i = t.mem "candidate_vmul_7" i) :
    ∃ a b, StageResult (model rest) limits original23.surfaceBody candidate23.surfaceBody written23 s t a b := by
  have left : original23.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original23.surfaceBody := rfl
  have right : candidate23.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate23.surfaceBody := rfl
  have sameWrite : written23=VeriTile.Triton.FP.FA4NativeNorm.Forward.written23 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage23 rest limits s t cap_vto_copy_1 cap_vmul_7 cap_candidate_vmul_7 cap_candidate_vto_copy_1 cap_vmul_8 cap_candidate_vmul_8 same0 same1

#axiomsClean pairedStage23
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
