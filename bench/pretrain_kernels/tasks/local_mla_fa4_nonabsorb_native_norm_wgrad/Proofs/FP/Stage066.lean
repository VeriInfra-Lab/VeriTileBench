import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage066

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written66 : RegionPair := ⟨"vmul_20","candidate_vmul_20",131072⟩

theorem pairedStage66 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm_4 : 131072 ≤ limits "vbmm_4") (cap_candidate_vbmm_4 : 131072 ≤ limits "candidate_vbmm_4") (cap_vmul_20 : 131072 ≤ limits "vmul_20") (cap_candidate_vmul_20 : 131072 ≤ limits "candidate_vmul_20") (same0 : ∀ i, i < 131072 → s.mem "vbmm_4" i = t.mem "candidate_vbmm_4" i) :
    ∃ a b, StageResult (model rest) limits original66.surfaceBody candidate66.surfaceBody written66 s t a b := by
  have left : original66.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original66.surfaceBody := rfl
  have right : candidate66.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate66.surfaceBody := rfl
  have sameWrite : written66=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written66 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage66 rest limits s t cap_vbmm_4 cap_candidate_vbmm_4 cap_vmul_20 cap_candidate_vmul_20 same0

#axiomsClean pairedStage66
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
