import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage000

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written0 : RegionPair := ⟨"vmul","candidate_vmul",131072⟩

theorem pairedStage0 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_parameter0 : 131072 ≤ limits "parameter0") (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (same0 : ∀ i, i < 131072 → s.mem "parameter0" i = t.mem "parameter0" i) :
    ∃ a b, StageResult (model rest) limits original0.surfaceBody candidate0.surfaceBody written0 s t a b := by
  have left : original0.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original0.surfaceBody := rfl
  have right : candidate0.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate0.surfaceBody := rfl
  have sameWrite : written0=VeriTile.Triton.FP.FA4NativeNorm.Forward.written0 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage0 rest limits s t cap_parameter0 cap_vmul cap_candidate_vmul same0

#axiomsClean pairedStage0
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
