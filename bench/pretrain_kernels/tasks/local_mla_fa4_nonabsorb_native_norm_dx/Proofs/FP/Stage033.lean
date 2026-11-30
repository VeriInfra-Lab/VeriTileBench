import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage033

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written33 : RegionPair := ⟨"vmul_10","candidate_vmul_10",65536⟩

theorem pairedStage33 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_4 : 256 ≤ limits "vto_copy_4") (cap_vmul_9 : 65536 ≤ limits "vmul_9") (cap_candidate_vmul_9 : 65536 ≤ limits "candidate_vmul_9") (cap_candidate_vto_copy_4 : 256 ≤ limits "candidate_vto_copy_4") (cap_vmul_10 : 65536 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 65536 ≤ limits "candidate_vmul_10") (same0 : ∀ i, i < 256 → s.mem "vto_copy_4" i = t.mem "candidate_vto_copy_4" i) (same1 : ∀ i, i < 65536 → s.mem "vmul_9" i = t.mem "candidate_vmul_9" i) :
    ∃ a b, StageResult (model rest) limits original33.surfaceBody candidate33.surfaceBody written33 s t a b := by
  have left : original33.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original33.surfaceBody := rfl
  have right : candidate33.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate33.surfaceBody := rfl
  have sameWrite : written33=VeriTile.Triton.FP.FA4NativeNorm.Forward.written33 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage33 rest limits s t cap_vto_copy_4 cap_vmul_9 cap_candidate_vmul_9 cap_candidate_vto_copy_4 cap_vmul_10 cap_candidate_vmul_10 same0 same1

#axiomsClean pairedStage33
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
