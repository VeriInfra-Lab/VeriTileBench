import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage002

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written2 : RegionPair := ⟨"vadd","candidate_vadd",256⟩

theorem pairedStage2 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_1 : 256 ≤ limits "vmul_1") (cap_candidate_vmul_1 : 256 ≤ limits "candidate_vmul_1") (cap_vadd : 256 ≤ limits "vadd") (cap_candidate_vadd : 256 ≤ limits "candidate_vadd") (same0 : ∀ i, i < 256 → s.mem "vmul_1" i = t.mem "candidate_vmul_1" i) :
    ∃ a b, StageResult (model rest) limits original2.surfaceBody candidate2.surfaceBody written2 s t a b := by
  have left : original2.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original2.surfaceBody := rfl
  have right : candidate2.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate2.surfaceBody := rfl
  have sameWrite : written2=VeriTile.Triton.FP.FA4NativeNorm.Forward.written2 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage2 rest limits s t cap_vmul_1 cap_candidate_vmul_1 cap_vadd cap_candidate_vadd same0

#axiomsClean pairedStage2
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
