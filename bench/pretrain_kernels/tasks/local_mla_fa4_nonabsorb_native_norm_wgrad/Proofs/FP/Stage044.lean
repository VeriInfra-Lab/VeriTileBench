import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage044

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written44 : RegionPair := ⟨"vsub_1","candidate_vsub_1",8192⟩

theorem pairedStage44 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_15 : 8192 ≤ limits "vmul_15") (cap_vmul_16 : 8192 ≤ limits "vmul_16") (cap_candidate_vmul_15 : 8192 ≤ limits "candidate_vmul_15") (cap_candidate_vmul_16 : 8192 ≤ limits "candidate_vmul_16") (cap_vsub_1 : 8192 ≤ limits "vsub_1") (cap_candidate_vsub_1 : 8192 ≤ limits "candidate_vsub_1") (same0 : ∀ i, i < 8192 → s.mem "vmul_15" i = t.mem "candidate_vmul_15" i) (same1 : ∀ i, i < 8192 → s.mem "vmul_16" i = t.mem "candidate_vmul_16" i) :
    ∃ a b, StageResult (model rest) limits original44.surfaceBody candidate44.surfaceBody written44 s t a b := by
  have left : original44.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original44.surfaceBody := rfl
  have right : candidate44.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate44.surfaceBody := rfl
  have sameWrite : written44=VeriTile.Triton.FP.FA4NativeNorm.Forward.written44 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage44 rest limits s t cap_vmul_15 cap_vmul_16 cap_candidate_vmul_15 cap_candidate_vmul_16 cap_vsub_1 cap_candidate_vsub_1 same0 same1

#axiomsClean pairedStage44
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
