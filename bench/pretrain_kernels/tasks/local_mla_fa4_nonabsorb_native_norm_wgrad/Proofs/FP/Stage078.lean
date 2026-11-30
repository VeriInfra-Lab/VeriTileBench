import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage078

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written78 : RegionPair := ⟨"vmasked_fill_4","candidate_vmasked_fill_4",131072⟩

theorem pairedStage78 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_vsoftmax_backward_data : 131072 ≤ limits "vsoftmax_backward_data") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (cap_candidate_vsoftmax_backward_data : 131072 ≤ limits "candidate_vsoftmax_backward_data") (cap_vmasked_fill_4 : 131072 ≤ limits "vmasked_fill_4") (cap_candidate_vmasked_fill_4 : 131072 ≤ limits "candidate_vmasked_fill_4") (same0 : ∀ i, i < 16384 → s.mem "vgt_1" i = t.mem "candidate_vgt_1" i) (same1 : ∀ i, i < 131072 → s.mem "vsoftmax_backward_data" i = t.mem "candidate_vsoftmax_backward_data" i) :
    ∃ a b, StageResult (model rest) limits original78.surfaceBody candidate78.surfaceBody written78 s t a b := by
  have left : original78.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original78.surfaceBody := rfl
  have right : candidate78.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate78.surfaceBody := rfl
  have sameWrite : written78=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written78 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage78 rest limits s t cap_vgt_1 cap_vsoftmax_backward_data cap_candidate_vgt_1 cap_candidate_vsoftmax_backward_data cap_vmasked_fill_4 cap_candidate_vmasked_fill_4 same0 same1

#axiomsClean pairedStage78
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
