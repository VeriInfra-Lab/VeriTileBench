import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage073

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written73 : RegionPair := ⟨"vmm_4","candidate_vmm_4",262144⟩

theorem pairedStage73 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input1 : 131072 ≤ limits "input1") (cap_vto_copy_6 : 524288 ≤ limits "vto_copy_6") (cap_candidate_vto_copy_6 : 524288 ≤ limits "candidate_vto_copy_6") (cap_vmm_4 : 262144 ≤ limits "vmm_4") (cap_candidate_vmm_4 : 262144 ≤ limits "candidate_vmm_4") (same0 : ∀ i, i < 131072 → s.mem "input1" i = t.mem "input1" i) (same1 : ∀ i, i < 524288 → s.mem "vto_copy_6" i = t.mem "candidate_vto_copy_6" i) :
    ∃ a b, StageResult (model rest) limits original73.surfaceBody candidate73.surfaceBody written73 s t a b := by
  have left : original73.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original73.surfaceBody := rfl
  have right : candidate73.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate73.surfaceBody := rfl
  have sameWrite : written73=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written73 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage73 rest limits s t cap_input1 cap_vto_copy_6 cap_candidate_vto_copy_6 cap_vmm_4 cap_candidate_vmm_4 same0 same1

#axiomsClean pairedStage73
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
