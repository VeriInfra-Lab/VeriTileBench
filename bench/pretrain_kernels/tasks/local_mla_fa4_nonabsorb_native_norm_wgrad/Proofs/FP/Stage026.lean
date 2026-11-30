import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage026

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written26 : RegionPair := ⟨"vmm_2","candidate_vmm_2",81920⟩

theorem pairedStage26 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 131072 ≤ limits "input0") (cap_vto_copy_3 : 163840 ≤ limits "vto_copy_3") (cap_candidate_vto_copy_3 : 163840 ≤ limits "candidate_vto_copy_3") (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (same0 : ∀ i, i < 131072 → s.mem "input0" i = t.mem "input0" i) (same1 : ∀ i, i < 163840 → s.mem "vto_copy_3" i = t.mem "candidate_vto_copy_3" i) :
    ∃ a b, StageResult (model rest) limits original26.surfaceBody candidate26.surfaceBody written26 s t a b := by
  have left : original26.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original26.surfaceBody := rfl
  have right : candidate26.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate26.surfaceBody := rfl
  have sameWrite : written26=VeriTile.Triton.FP.FA4NativeNorm.Forward.written26 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage26 rest limits s t cap_input0 cap_vto_copy_3 cap_candidate_vto_copy_3 cap_vmm_2 cap_candidate_vmm_2 same0 same1

#axiomsClean pairedStage26
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
