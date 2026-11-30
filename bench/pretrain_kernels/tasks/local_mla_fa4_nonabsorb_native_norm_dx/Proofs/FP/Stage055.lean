import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage055

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written55 : RegionPair := ⟨"vbmm_2","candidate_vbmm_2",131072⟩

theorem pairedStage55 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_20 : 196608 ≤ limits "vto_copy_20") (cap_vto_copy_21 : 196608 ≤ limits "vto_copy_21") (cap_candidate_vto_copy_20 : 196608 ≤ limits "candidate_vto_copy_20") (cap_candidate_vto_copy_21 : 196608 ≤ limits "candidate_vto_copy_21") (cap_vbmm_2 : 131072 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 131072 ≤ limits "candidate_vbmm_2") (same0 : ∀ i, i < 196608 → s.mem "vto_copy_20" i = t.mem "candidate_vto_copy_20" i) (same1 : ∀ i, i < 196608 → s.mem "vto_copy_21" i = t.mem "candidate_vto_copy_21" i) :
    ∃ a b, StageResult (model rest) limits original55.surfaceBody candidate55.surfaceBody written55 s t a b := by
  have left : original55.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original55.surfaceBody := rfl
  have right : candidate55.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate55.surfaceBody := rfl
  have sameWrite : written55=VeriTile.Triton.FP.FA4NativeNorm.Forward.written55 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage55 rest limits s t cap_vto_copy_20 cap_vto_copy_21 cap_candidate_vto_copy_20 cap_candidate_vto_copy_21 cap_vbmm_2 cap_candidate_vbmm_2 same0 same1

#axiomsClean pairedStage55
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
