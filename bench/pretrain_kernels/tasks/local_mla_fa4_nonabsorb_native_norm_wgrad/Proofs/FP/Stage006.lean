import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage006

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written6 : RegionPair := ⟨"vadd_1","candidate_vadd_1",256⟩

theorem pairedStage6 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_4 : 256 ≤ limits "vmul_4") (cap_candidate_vmul_4 : 256 ≤ limits "candidate_vmul_4") (cap_vadd_1 : 256 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 256 ≤ limits "candidate_vadd_1") (same0 : ∀ i, i < 256 → s.mem "vmul_4" i = t.mem "candidate_vmul_4" i) :
    ∃ a b, StageResult (model rest) limits original6.surfaceBody candidate6.surfaceBody written6 s t a b := by
  have left : original6.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original6.surfaceBody := rfl
  have right : candidate6.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate6.surfaceBody := rfl
  have sameWrite : written6=VeriTile.Triton.FP.FA4NativeNorm.Forward.written6 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage6 rest limits s t cap_vmul_4 cap_candidate_vmul_4 cap_vadd_1 cap_candidate_vadd_1 same0

#axiomsClean pairedStage6
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
