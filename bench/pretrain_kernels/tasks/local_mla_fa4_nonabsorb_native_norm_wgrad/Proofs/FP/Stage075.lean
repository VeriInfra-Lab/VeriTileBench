import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage075

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written75 : RegionPair := ⟨"vbmm_7","candidate_vbmm_7",131072⟩

theorem pairedStage75 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_vbmm_1 : 262144 ≤ limits "vbmm_1") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (cap_candidate_vbmm_1 : 262144 ≤ limits "candidate_vbmm_1") (cap_vbmm_7 : 131072 ≤ limits "vbmm_7") (cap_candidate_vbmm_7 : 131072 ≤ limits "candidate_vbmm_7") (same0 : ∀ i, i < 262144 → s.mem "vmm_4" i = t.mem "candidate_vmm_4" i) (same1 : ∀ i, i < 262144 → s.mem "vbmm_1" i = t.mem "candidate_vbmm_1" i) :
    ∃ a b, StageResult (model rest) limits original75.surfaceBody candidate75.surfaceBody written75 s t a b := by
  have left : original75.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original75.surfaceBody := rfl
  have right : candidate75.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate75.surfaceBody := rfl
  have sameWrite : written75=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written75 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage75 rest limits s t cap_vmm_4 cap_vbmm_1 cap_candidate_vmm_4 cap_candidate_vbmm_1 cap_vbmm_7 cap_candidate_vbmm_7 same0 same1

#axiomsClean pairedStage75
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
