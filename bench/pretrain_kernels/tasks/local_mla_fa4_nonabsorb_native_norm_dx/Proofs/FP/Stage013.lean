import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage013

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written13 : RegionPair := ⟨"vto_copy_4","candidate_vto_copy_4",256⟩

theorem pairedStage13 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vadd_1 : 256 ≤ limits "vadd_1") (cap_candidate_vadd_1 : 256 ≤ limits "candidate_vadd_1") (cap_vto_copy_4 : 256 ≤ limits "vto_copy_4") (cap_candidate_vto_copy_4 : 256 ≤ limits "candidate_vto_copy_4") (same0 : ∀ i, i < 256 → s.mem "vadd_1" i = t.mem "candidate_vadd_1" i) :
    ∃ a b, StageResult (model rest) limits original13.surfaceBody candidate13.surfaceBody written13 s t a b := by
  have left : original13.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original13.surfaceBody := rfl
  have right : candidate13.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate13.surfaceBody := rfl
  have sameWrite : written13=VeriTile.Triton.FP.FA4NativeNorm.Forward.written13 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage13 rest limits s t cap_vadd_1 cap_candidate_vadd_1 cap_vto_copy_4 cap_candidate_vto_copy_4 same0

#axiomsClean pairedStage13
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
