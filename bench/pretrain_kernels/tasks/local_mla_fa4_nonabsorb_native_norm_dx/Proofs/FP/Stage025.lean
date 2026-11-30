import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage025

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written25 : RegionPair := ⟨"vmm_1","candidate_vmm_1",393216⟩

theorem pairedStage25 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_17 : 65536 ≤ limits "vto_copy_17") (cap_vto_copy_2 : 393216 ≤ limits "vto_copy_2") (cap_candidate_vto_copy_17 : 65536 ≤ limits "candidate_vto_copy_17") (cap_candidate_vto_copy_2 : 393216 ≤ limits "candidate_vto_copy_2") (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (same0 : ∀ i, i < 65536 → s.mem "vto_copy_17" i = t.mem "candidate_vto_copy_17" i) (same1 : ∀ i, i < 393216 → s.mem "vto_copy_2" i = t.mem "candidate_vto_copy_2" i) :
    ∃ a b, StageResult (model rest) limits original25.surfaceBody candidate25.surfaceBody written25 s t a b := by
  have left : original25.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original25.surfaceBody := rfl
  have right : candidate25.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate25.surfaceBody := rfl
  have sameWrite : written25=VeriTile.Triton.FP.FA4NativeNorm.Forward.written25 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage25 rest limits s t cap_vto_copy_17 cap_vto_copy_2 cap_candidate_vto_copy_17 cap_candidate_vto_copy_2 cap_vmm_1 cap_candidate_vmm_1 same0 same1

#axiomsClean pairedStage25
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
