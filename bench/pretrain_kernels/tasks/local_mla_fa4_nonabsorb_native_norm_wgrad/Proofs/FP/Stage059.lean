import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage059

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written59 : RegionPair := ⟨"vgt","candidate_vgt",16384⟩

theorem pairedStage59 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub_2 : 128 ≤ limits "vsub_2") (cap_candidate_vsub_2 : 128 ≤ limits "candidate_vsub_2") (cap_vgt : 16384 ≤ limits "vgt") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (same0 : ∀ i, i < 128 → s.mem "vsub_2" i = t.mem "candidate_vsub_2" i) :
    ∃ a b, StageResult (model rest) limits original59.surfaceBody candidate59.surfaceBody written59 s t a b := by
  have left : original59.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original59.surfaceBody := rfl
  have right : candidate59.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate59.surfaceBody := rfl
  have sameWrite : written59=VeriTile.Triton.FP.FA4NativeNorm.Forward.written59 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage59 rest limits s t cap_vsub_2 cap_candidate_vsub_2 cap_vgt cap_candidate_vgt same0

#axiomsClean pairedStage59
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
