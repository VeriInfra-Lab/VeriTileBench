import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage046

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written46 : RegionPair := ⟨"vmul_18","candidate_vmul_18",8192⟩

theorem pairedStage46 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmm_2 : 81920 ≤ limits "vmm_2") (cap_candidate_vmm_2 : 81920 ≤ limits "candidate_vmm_2") (cap_vmul_18 : 8192 ≤ limits "vmul_18") (cap_candidate_vmul_18 : 8192 ≤ limits "candidate_vmul_18") (same0 : ∀ i, i < 81920 → s.mem "vmm_2" i = t.mem "candidate_vmm_2" i) :
    ∃ a b, StageResult (model rest) limits original46.surfaceBody candidate46.surfaceBody written46 s t a b := by
  have left : original46.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original46.surfaceBody := rfl
  have right : candidate46.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate46.surfaceBody := rfl
  have sameWrite : written46=VeriTile.Triton.FP.FA4NativeNorm.Forward.written46 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage46 rest limits s t cap_vmm_2 cap_candidate_vmm_2 cap_vmul_18 cap_candidate_vmul_18 same0

#axiomsClean pairedStage46
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
