import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage048

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written48 : RegionPair := ⟨"vcat_1","candidate_vcat_1",16384⟩

theorem pairedStage48 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsub_1 : 8192 ≤ limits "vsub_1") (cap_vadd_5 : 8192 ≤ limits "vadd_5") (cap_candidate_vsub_1 : 8192 ≤ limits "candidate_vsub_1") (cap_candidate_vadd_5 : 8192 ≤ limits "candidate_vadd_5") (cap_vcat_1 : 16384 ≤ limits "vcat_1") (cap_candidate_vcat_1 : 16384 ≤ limits "candidate_vcat_1") (same0 : ∀ i, i < 8192 → s.mem "vsub_1" i = t.mem "candidate_vsub_1" i) (same1 : ∀ i, i < 8192 → s.mem "vadd_5" i = t.mem "candidate_vadd_5" i) :
    ∃ a b, StageResult (model rest) limits original48.surfaceBody candidate48.surfaceBody written48 s t a b := by
  have left : original48.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original48.surfaceBody := rfl
  have right : candidate48.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate48.surfaceBody := rfl
  have sameWrite : written48=VeriTile.Triton.FP.FA4NativeNorm.Forward.written48 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage48 rest limits s t cap_vsub_1 cap_vadd_5 cap_candidate_vsub_1 cap_candidate_vadd_5 cap_vcat_1 cap_candidate_vcat_1 same0 same1

#axiomsClean pairedStage48
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
