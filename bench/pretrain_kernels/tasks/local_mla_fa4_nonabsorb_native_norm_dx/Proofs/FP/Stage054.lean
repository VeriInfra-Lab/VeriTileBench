import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage054

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written54 : RegionPair := ⟨"vto_copy_21","candidate_vto_copy_21",196608⟩

theorem pairedStage54 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vcat_3 : 393216 ≤ limits "vcat_3") (cap_candidate_vcat_3 : 393216 ≤ limits "candidate_vcat_3") (cap_vto_copy_21 : 196608 ≤ limits "vto_copy_21") (cap_candidate_vto_copy_21 : 196608 ≤ limits "candidate_vto_copy_21") (same0 : ∀ i, i < 393216 → s.mem "vcat_3" i = t.mem "candidate_vcat_3" i) :
    ∃ a b, StageResult (model rest) limits original54.surfaceBody candidate54.surfaceBody written54 s t a b := by
  have left : original54.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original54.surfaceBody := rfl
  have right : candidate54.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate54.surfaceBody := rfl
  have sameWrite : written54=VeriTile.Triton.FP.FA4NativeNorm.Forward.written54 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage54 rest limits s t cap_vcat_3 cap_candidate_vcat_3 cap_vto_copy_21 cap_candidate_vto_copy_21 same0

#axiomsClean pairedStage54
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
