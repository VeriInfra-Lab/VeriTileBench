import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage056

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written56 : RegionPair := ⟨"vmul_19","candidate_vmul_19",131072⟩

theorem pairedStage56 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_2 : 131072 ≤ limits "vbmm_2") (cap_candidate_vbmm_2 : 131072 ≤ limits "candidate_vbmm_2") (cap_vmul_19 : 131072 ≤ limits "vmul_19") (cap_candidate_vmul_19 : 131072 ≤ limits "candidate_vmul_19") (same0 : ∀ i, i < 131072 → s.mem "vbmm_2" i = t.mem "candidate_vbmm_2" i) :
    ∃ a b, StageResult (model rest) limits original56.surfaceBody candidate56.surfaceBody written56 s t a b := by
  have left : original56.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original56.surfaceBody := rfl
  have right : candidate56.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate56.surfaceBody := rfl
  have sameWrite : written56=VeriTile.Triton.FP.FA4NativeNorm.Forward.written56 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage56 rest limits s t cap_vbmm_2 cap_candidate_vbmm_2 cap_vmul_19 cap_candidate_vmul_19 same0

#axiomsClean pairedStage56
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
