import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage024

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written24 : RegionPair := ⟨"vto_copy_17","candidate_vto_copy_17",65536⟩

theorem pairedStage24 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_8 : 65536 ≤ limits "vmul_8") (cap_candidate_vmul_8 : 65536 ≤ limits "candidate_vmul_8") (cap_vto_copy_17 : 65536 ≤ limits "vto_copy_17") (cap_candidate_vto_copy_17 : 65536 ≤ limits "candidate_vto_copy_17") (same0 : ∀ i, i < 65536 → s.mem "vmul_8" i = t.mem "candidate_vmul_8" i) :
    ∃ a b, StageResult (model rest) limits original24.surfaceBody candidate24.surfaceBody written24 s t a b := by
  have left : original24.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original24.surfaceBody := rfl
  have right : candidate24.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate24.surfaceBody := rfl
  have sameWrite : written24=VeriTile.Triton.FP.FA4NativeNorm.Forward.written24 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage24 rest limits s t cap_vmul_8 cap_candidate_vmul_8 cap_vto_copy_17 cap_candidate_vto_copy_17 same0

#axiomsClean pairedStage24
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
