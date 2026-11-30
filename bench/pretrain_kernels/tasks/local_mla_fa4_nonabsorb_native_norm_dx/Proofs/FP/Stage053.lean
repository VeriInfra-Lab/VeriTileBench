import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage053

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written53 : RegionPair := ⟨"vto_copy_20","candidate_vto_copy_20",196608⟩

theorem pairedStage53 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vcat_2 : 393216 ≤ limits "vcat_2") (cap_candidate_vcat_2 : 393216 ≤ limits "candidate_vcat_2") (cap_vto_copy_20 : 196608 ≤ limits "vto_copy_20") (cap_candidate_vto_copy_20 : 196608 ≤ limits "candidate_vto_copy_20") (same0 : ∀ i, i < 393216 → s.mem "vcat_2" i = t.mem "candidate_vcat_2" i) :
    ∃ a b, StageResult (model rest) limits original53.surfaceBody candidate53.surfaceBody written53 s t a b := by
  have left : original53.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original53.surfaceBody := rfl
  have right : candidate53.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate53.surfaceBody := rfl
  have sameWrite : written53=VeriTile.Triton.FP.FA4NativeNorm.Forward.written53 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage53 rest limits s t cap_vcat_2 cap_candidate_vcat_2 cap_vto_copy_20 cap_candidate_vto_copy_20 same0

#axiomsClean pairedStage53
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
