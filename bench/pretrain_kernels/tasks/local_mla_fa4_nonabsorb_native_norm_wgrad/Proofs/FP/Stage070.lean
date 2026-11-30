import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Stage070

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written70 : RegionPair := ⟨"vmasked_fill_3","candidate_vmasked_fill_3",131072⟩

theorem pairedStage70 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt_1 : 16384 ≤ limits "vgt_1") (cap_vmul_20 : 131072 ≤ limits "vmul_20") (cap_candidate_vgt_1 : 16384 ≤ limits "candidate_vgt_1") (cap_candidate_vmul_20 : 131072 ≤ limits "candidate_vmul_20") (cap_vmasked_fill_3 : 131072 ≤ limits "vmasked_fill_3") (cap_candidate_vmasked_fill_3 : 131072 ≤ limits "candidate_vmasked_fill_3") (same0 : ∀ i, i < 16384 → s.mem "vgt_1" i = t.mem "candidate_vgt_1" i) (same1 : ∀ i, i < 131072 → s.mem "vmul_20" i = t.mem "candidate_vmul_20" i) :
    ∃ a b, StageResult (model rest) limits original70.surfaceBody candidate70.surfaceBody written70 s t a b := by
  have left : original70.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.original70.surfaceBody := rfl
  have right : candidate70.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.candidate70.surfaceBody := rfl
  have sameWrite : written70=VeriTile.Triton.FP.FA4NativeNorm.InputGradient.written70 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.InputGradient.pairedStage70 rest limits s t cap_vgt_1 cap_vmul_20 cap_candidate_vgt_1 cap_candidate_vmul_20 cap_vmasked_fill_3 cap_candidate_vmasked_fill_3 same0 same1

#axiomsClean pairedStage70
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
