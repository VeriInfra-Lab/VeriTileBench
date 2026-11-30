import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage009

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written9 : RegionPair := ⟨"vto_copy","candidate_vto_copy",131072⟩

theorem pairedStage9 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul : 131072 ≤ limits "vmul") (cap_candidate_vmul : 131072 ≤ limits "candidate_vmul") (cap_vto_copy : 131072 ≤ limits "vto_copy") (cap_candidate_vto_copy : 131072 ≤ limits "candidate_vto_copy") (same0 : ∀ i, i < 131072 → s.mem "vmul" i = t.mem "candidate_vmul" i) :
    ∃ a b, StageResult (model rest) limits original9.surfaceBody candidate9.surfaceBody written9 s t a b := by
  have left : original9.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original9.surfaceBody := rfl
  have right : candidate9.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate9.surfaceBody := rfl
  have sameWrite : written9=VeriTile.Triton.FP.FA4NativeNorm.Forward.written9 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage9 rest limits s t cap_vmul cap_candidate_vmul cap_vto_copy cap_candidate_vto_copy same0

#axiomsClean pairedStage9
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
