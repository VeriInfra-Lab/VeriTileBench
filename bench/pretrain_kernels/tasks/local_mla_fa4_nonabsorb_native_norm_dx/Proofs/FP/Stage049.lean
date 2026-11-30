import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage049

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written49 : RegionPair := ⟨"vbmm","candidate_vbmm",262144⟩

theorem pairedStage49 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_19 : 65536 ≤ limits "vto_copy_19") (cap_vto_copy_5 : 524288 ≤ limits "vto_copy_5") (cap_candidate_vto_copy_19 : 65536 ≤ limits "candidate_vto_copy_19") (cap_candidate_vto_copy_5 : 524288 ≤ limits "candidate_vto_copy_5") (cap_vbmm : 262144 ≤ limits "vbmm") (cap_candidate_vbmm : 262144 ≤ limits "candidate_vbmm") (same0 : ∀ i, i < 65536 → s.mem "vto_copy_19" i = t.mem "candidate_vto_copy_19" i) (same1 : ∀ i, i < 524288 → s.mem "vto_copy_5" i = t.mem "candidate_vto_copy_5" i) :
    ∃ a b, StageResult (model rest) limits original49.surfaceBody candidate49.surfaceBody written49 s t a b := by
  have left : original49.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original49.surfaceBody := rfl
  have right : candidate49.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate49.surfaceBody := rfl
  have sameWrite : written49=VeriTile.Triton.FP.FA4NativeNorm.Forward.written49 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage49 rest limits s t cap_vto_copy_19 cap_vto_copy_5 cap_candidate_vto_copy_19 cap_candidate_vto_copy_5 cap_vbmm cap_candidate_vbmm same0 same1

#axiomsClean pairedStage49
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
