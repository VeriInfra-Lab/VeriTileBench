import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage051

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written51 : RegionPair := ⟨"vcat_2","candidate_vcat_2",393216⟩

theorem pairedStage51 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_1 : 393216 ≤ limits "vmm_1") (cap_vcat : 131072 ≤ limits "vcat") (cap_candidate_vmm_1 : 393216 ≤ limits "candidate_vmm_1") (cap_candidate_vcat : 131072 ≤ limits "candidate_vcat") (cap_vcat_2 : 393216 ≤ limits "vcat_2") (cap_candidate_vcat_2 : 393216 ≤ limits "candidate_vcat_2") (same0 : ∀ i, i < 393216 → s.mem "vmm_1" i = t.mem "candidate_vmm_1" i) (same1 : ∀ i, i < 131072 → s.mem "vcat" i = t.mem "candidate_vcat" i) :
    ∃ a b, StageResult (model rest) limits original51.surfaceBody candidate51.surfaceBody written51 s t a b := by
  have left : original51.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original51.surfaceBody := rfl
  have right : candidate51.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate51.surfaceBody := rfl
  have sameWrite : written51=VeriTile.Triton.FP.FA4NativeNorm.Forward.written51 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage51 rest limits s t cap_vmm_1 cap_vcat cap_candidate_vmm_1 cap_candidate_vcat cap_vcat_2 cap_candidate_vcat_2 same0 same1

#axiomsClean pairedStage51
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
