import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage040

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written40 : RegionPair := ⟨"vadd_4","candidate_vadd_4",65536⟩

theorem pairedStage40 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_13 : 65536 ≤ limits "vmul_13") (cap_vmul_14 : 65536 ≤ limits "vmul_14") (cap_candidate_vmul_13 : 65536 ≤ limits "candidate_vmul_13") (cap_candidate_vmul_14 : 65536 ≤ limits "candidate_vmul_14") (cap_vadd_4 : 65536 ≤ limits "vadd_4") (cap_candidate_vadd_4 : 65536 ≤ limits "candidate_vadd_4") (same0 : ∀ i, i < 65536 → s.mem "vmul_13" i = t.mem "candidate_vmul_13" i) (same1 : ∀ i, i < 65536 → s.mem "vmul_14" i = t.mem "candidate_vmul_14" i) :
    ∃ a b, StageResult (model rest) limits original40.surfaceBody candidate40.surfaceBody written40 s t a b := by
  have left : original40.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original40.surfaceBody := rfl
  have right : candidate40.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate40.surfaceBody := rfl
  have sameWrite : written40=VeriTile.Triton.FP.FA4NativeNorm.Forward.written40 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage40 rest limits s t cap_vmul_13 cap_vmul_14 cap_candidate_vmul_13 cap_candidate_vmul_14 cap_vadd_4 cap_candidate_vadd_4 same0 same1

#axiomsClean pairedStage40
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
