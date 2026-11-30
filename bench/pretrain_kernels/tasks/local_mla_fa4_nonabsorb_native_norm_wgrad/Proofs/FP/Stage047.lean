import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage047

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written47 : RegionPair := ⟨"vadd_5","candidate_vadd_5",8192⟩

theorem pairedStage47 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_17 : 8192 ≤ limits "vmul_17") (cap_vmul_18 : 8192 ≤ limits "vmul_18") (cap_candidate_vmul_17 : 8192 ≤ limits "candidate_vmul_17") (cap_candidate_vmul_18 : 8192 ≤ limits "candidate_vmul_18") (cap_vadd_5 : 8192 ≤ limits "vadd_5") (cap_candidate_vadd_5 : 8192 ≤ limits "candidate_vadd_5") (same0 : ∀ i, i < 8192 → s.mem "vmul_17" i = t.mem "candidate_vmul_17" i) (same1 : ∀ i, i < 8192 → s.mem "vmul_18" i = t.mem "candidate_vmul_18" i) :
    ∃ a b, StageResult (model rest) limits original47.surfaceBody candidate47.surfaceBody written47 s t a b := by
  have left : original47.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original47.surfaceBody := rfl
  have right : candidate47.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate47.surfaceBody := rfl
  have sameWrite : written47=VeriTile.Triton.FP.FA4NativeNorm.Forward.written47 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage47 rest limits s t cap_vmul_17 cap_vmul_18 cap_candidate_vmul_17 cap_candidate_vmul_18 cap_vadd_5 cap_candidate_vadd_5 same0 same1

#axiomsClean pairedStage47
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
