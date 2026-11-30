import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage017

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written17 : RegionPair := ⟨"vto_copy_16","candidate_vto_copy_16",65536⟩

theorem pairedStage17 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm : 65536 ≤ limits "vmm") (cap_candidate_vmm : 65536 ≤ limits "candidate_vmm") (cap_vto_copy_16 : 65536 ≤ limits "vto_copy_16") (cap_candidate_vto_copy_16 : 65536 ≤ limits "candidate_vto_copy_16") (same0 : ∀ i, i < 65536 → s.mem "vmm" i = t.mem "candidate_vmm" i) :
    ∃ a b, StageResult (model rest) limits original17.surfaceBody candidate17.surfaceBody written17 s t a b := by
  have left : original17.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original17.surfaceBody := rfl
  have right : candidate17.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate17.surfaceBody := rfl
  have sameWrite : written17=VeriTile.Triton.FP.FA4NativeNorm.Forward.written17 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage17 rest limits s t cap_vmm cap_candidate_vmm cap_vto_copy_16 cap_candidate_vto_copy_16 same0

#axiomsClean pairedStage17
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
