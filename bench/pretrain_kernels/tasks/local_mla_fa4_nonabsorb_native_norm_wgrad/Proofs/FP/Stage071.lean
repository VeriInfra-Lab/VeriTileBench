import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage071

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written71 : RegionPair := ⟨"vsoftmax_1","candidate_vsoftmax_1",131072⟩

theorem pairedStage71 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (cap_vsoftmax_1 : 131072 ≤ limits "vsoftmax_1") (cap_candidate_vsoftmax_1 : 131072 ≤ limits "candidate_vsoftmax_1") (same0 : ∀ i, i < 131072 → s.mem "vmasked_fill_3" i = t.mem "candidate_vmasked_fill_3" i) :
    ∃ a b, StageResult (model rest) limits original71.surfaceBody candidate71.surfaceBody written71 s t a b := by
  have left : original71.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original71.surfaceBody := rfl
  have right : candidate71.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate71.surfaceBody := rfl
  have sameWrite : written71=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written71 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage71 rest limits s t cap_vmasked_fill_3 cap_candidate_vmasked_fill_3 cap_vsoftmax_1 cap_candidate_vsoftmax_1 same0

#axiomsClean pairedStage71
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
