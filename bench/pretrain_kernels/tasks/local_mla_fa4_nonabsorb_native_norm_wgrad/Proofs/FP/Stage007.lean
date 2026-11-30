import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage007

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written7 : RegionPair := ⟨"vmul_5","candidate_vmul_5",524288⟩

theorem pairedStage7 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter5 : 524288 ≤ limits "parameter5") (cap_vmul_5 : 524288 ≤ limits "vmul_5") (cap_candidate_vmul_5 : 524288 ≤ limits "candidate_vmul_5") (same0 : ∀ i, i < 524288 → s.mem "parameter5" i = t.mem "parameter5" i) :
    ∃ a b, StageResult (model rest) limits original7.surfaceBody candidate7.surfaceBody written7 s t a b := by
  have left : original7.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original7.surfaceBody := rfl
  have right : candidate7.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate7.surfaceBody := rfl
  have sameWrite : written7=VeriTile.Triton.FP.FA4NativeNorm.Forward.written7 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage7 rest limits s t cap_parameter5 cap_vmul_5 cap_candidate_vmul_5 same0

#axiomsClean pairedStage7
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
