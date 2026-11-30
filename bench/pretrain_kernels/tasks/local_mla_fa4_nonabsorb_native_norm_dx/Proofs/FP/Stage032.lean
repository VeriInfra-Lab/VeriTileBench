import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage032

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written32 : RegionPair := ⟨"vmul_9","candidate_vmul_9",65536⟩

theorem pairedStage32 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_18 : 65536 ≤ limits "vto_copy_18") (cap_vrsqrt_1 : 256 ≤ limits "vrsqrt_1") (cap_candidate_vto_copy_18 : 65536 ≤ limits "candidate_vto_copy_18") (cap_candidate_vrsqrt_1 : 256 ≤ limits "candidate_vrsqrt_1") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (same0 : ∀ i, i < 65536 → s.mem "vto_copy_18" i = t.mem "candidate_vto_copy_18" i) (same1 : ∀ i, i < 256 → s.mem "vrsqrt_1" i = t.mem "candidate_vrsqrt_1" i) :
    ∃ a b, StageResult (model rest) limits original32.surfaceBody candidate32.surfaceBody written32 s t a b := by
  have left : original32.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original32.surfaceBody := rfl
  have right : candidate32.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate32.surfaceBody := rfl
  have sameWrite : written32=VeriTile.Triton.FP.FA4NativeNorm.Forward.written32 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage32 rest limits s t cap_vto_copy_18 cap_vrsqrt_1 cap_candidate_vto_copy_18 cap_candidate_vrsqrt_1 cap_vmul_9 cap_candidate_vmul_9 same0 same1

#axiomsClean pairedStage32
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
