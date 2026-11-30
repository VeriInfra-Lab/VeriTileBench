import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage004

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written4 : RegionPair := ⟨"vmul_3","candidate_vmul_3",163840⟩

theorem pairedStage4 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter3 : 163840 ≤ limits "parameter3") (cap_vmul_3 : 163840 ≤ limits "vmul_3") (cap_candidate_vmul_3 : 163840 ≤ limits "candidate_vmul_3") (same0 : ∀ i, i < 163840 → s.mem "parameter3" i = t.mem "parameter3" i) :
    ∃ a b, StageResult (model rest) limits original4.surfaceBody candidate4.surfaceBody written4 s t a b := by
  have left : original4.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original4.surfaceBody := rfl
  have right : candidate4.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate4.surfaceBody := rfl
  have sameWrite : written4=VeriTile.Triton.FP.FA4NativeNorm.Forward.written4 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage4 rest limits s t cap_parameter3 cap_vmul_3 cap_candidate_vmul_3 same0

#axiomsClean pairedStage4
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
