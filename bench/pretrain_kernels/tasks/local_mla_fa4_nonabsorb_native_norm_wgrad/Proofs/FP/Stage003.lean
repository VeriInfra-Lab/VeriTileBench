import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage003

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written3 : RegionPair := ⟨"vmul_2","candidate_vmul_2",393216⟩

theorem pairedStage3 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter2 : 393216 ≤ limits "parameter2") (cap_vmul_2 : 393216 ≤ limits "vmul_2") (cap_candidate_vmul_2 : 393216 ≤ limits "candidate_vmul_2") (same0 : ∀ i, i < 393216 → s.mem "parameter2" i = t.mem "parameter2" i) :
    ∃ a b, StageResult (model rest) limits original3.surfaceBody candidate3.surfaceBody written3 s t a b := by
  have left : original3.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original3.surfaceBody := rfl
  have right : candidate3.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate3.surfaceBody := rfl
  have sameWrite : written3=VeriTile.Triton.FP.FA4NativeNorm.Forward.written3 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage3 rest limits s t cap_parameter2 cap_vmul_2 cap_candidate_vmul_2 same0

#axiomsClean pairedStage3
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
