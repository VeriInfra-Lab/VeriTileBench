import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage050

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written50 : RegionPair := ⟨"vbmm_1","candidate_vbmm_1",262144⟩

theorem pairedStage50 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_19 : 65536 ≤ limits "vto_copy_19") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vto_copy_19 : 65536 ≤ limits "candidate_vto_copy_19") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (cap_vbmm_1 : 262144 ≤ limits "vbmm_1") (cap_candidate_vbmm_1 : 262144 ≤ limits "candidate_vbmm_1") (same0 : ∀ i, i < 65536 → s.mem "vto_copy_19" i = t.mem "candidate_vto_copy_19" i) (same1 : ∀ i, i < 524288 → s.mem "vto_copy_5" i = t.mem "candidate_vto_copy_5" i) :
    ∃ a b, StageResult (model rest) limits original50.surfaceBody candidate50.surfaceBody written50 s t a b := by
  have left : original50.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original50.surfaceBody := rfl
  have right : candidate50.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate50.surfaceBody := rfl
  have sameWrite : written50=VeriTile.Triton.FP.FA4NativeNorm.Forward.written50 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage50 rest limits s t cap_vto_copy_19 cap_vto_copy_5 cap_candidate_vto_copy_19 cap_candidate_vto_copy_5 cap_vbmm_1 cap_candidate_vbmm_1 same0 same1

#axiomsClean pairedStage50
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
