import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage027

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written27 : RegionPair := ⟨"vto_copy_18","candidate_vto_copy_18",65536⟩

theorem pairedStage27 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (same0 : ∀ i, i < 81920 → s.mem "vmm_2" i = t.mem "candidate_vmm_2" i) :
    ∃ a b, StageResult (model rest) limits original27.surfaceBody candidate27.surfaceBody written27 s t a b := by
  have left : original27.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original27.surfaceBody := rfl
  have right : candidate27.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate27.surfaceBody := rfl
  have sameWrite : written27=VeriTile.Triton.FP.FA4NativeNorm.Forward.written27 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage27 rest limits s t cap_vmm_2 cap_candidate_vmm_2 cap_vto_copy_18 cap_candidate_vto_copy_18 same0

#axiomsClean pairedStage27
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
