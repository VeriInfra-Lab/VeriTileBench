import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage079

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written79 : RegionPair := ⟨"vmul_21","candidate_vmul_21",131072⟩

theorem pairedStage79 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmasked_fill_4 : 131072 ≤ limits "vmasked_fill_4") (cap_candidate_vmasked_fill_4 : 131072 ≤ limits "candidate_vmasked_fill_4") (cap_vmul_21 : 131072 ≤ limits "vmul_21") (cap_candidate_vmul_21 : 131072 ≤ limits "candidate_vmul_21") (same0 : ∀ i, i < 131072 → s.mem "vmasked_fill_4" i = t.mem "candidate_vmasked_fill_4" i) :
    ∃ a b, StageResult (model rest) limits original79.surfaceBody candidate79.surfaceBody written79 s t a b := by
  have left : original79.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original79.surfaceBody := rfl
  have right : candidate79.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate79.surfaceBody := rfl
  have sameWrite : written79=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written79 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage79 rest limits s t cap_vmasked_fill_4 cap_candidate_vmasked_fill_4 cap_vmul_21 cap_candidate_vmul_21 same0

#axiomsClean pairedStage79
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
