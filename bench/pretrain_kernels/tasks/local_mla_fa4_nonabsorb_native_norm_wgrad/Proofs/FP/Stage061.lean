import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage061

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written61 : RegionPair := ⟨"vsoftmax","candidate_vsoftmax",131072⟩

theorem pairedStage61 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_2 : 131072 ≤ limits "vmasked_fill_2") (cap_candidate_vmasked_fill_2 : 131072 ≤ limits "candidate_vmasked_fill_2") (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (same0 : ∀ i, i < 131072 → s.mem "vmasked_fill_2" i = t.mem "candidate_vmasked_fill_2" i) :
    ∃ a b, StageResult (model rest) limits original61.surfaceBody candidate61.surfaceBody written61 s t a b := by
  have left : original61.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original61.surfaceBody := rfl
  have right : candidate61.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate61.surfaceBody := rfl
  have sameWrite : written61=VeriTile.Triton.FP.FA4NativeNorm.Forward.written61 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage61 rest limits s t cap_vmasked_fill_2 cap_candidate_vmasked_fill_2 cap_vsoftmax cap_candidate_vsoftmax same0

#axiomsClean pairedStage61
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
