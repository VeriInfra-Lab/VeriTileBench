import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage041

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written41 : RegionPair := ⟨"vcat","candidate_vcat",131072⟩

theorem pairedStage41 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub : 65536 ≤ limits "vsub") (cap_vadd_4 : 65536 ≤ limits "vadd_4") (cap_candidate_vsub : 65536 ≤ limits "candidate_vsub") (cap_candidate_vadd_4 : 65536 ≤ limits "candidate_vadd_4") (cap_vcat : 131072 ≤ limits "vcat") (cap_candidate_vcat : 131072 ≤ limits "candidate_vcat") (same0 : ∀ i, i < 65536 → s.mem "vsub" i = t.mem "candidate_vsub" i) (same1 : ∀ i, i < 65536 → s.mem "vadd_4" i = t.mem "candidate_vadd_4" i) :
    ∃ a b, StageResult (model rest) limits original41.surfaceBody candidate41.surfaceBody written41 s t a b := by
  have left : original41.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original41.surfaceBody := rfl
  have right : candidate41.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate41.surfaceBody := rfl
  have sameWrite : written41=VeriTile.Triton.FP.FA4NativeNorm.Forward.written41 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage41 rest limits s t cap_vsub cap_vadd_4 cap_candidate_vsub cap_candidate_vadd_4 cap_vcat cap_candidate_vcat same0 same1

#axiomsClean pairedStage41
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
