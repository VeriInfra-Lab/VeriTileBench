import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage020

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written20 : RegionPair := ⟨"vadd_2","candidate_vadd_2",256⟩

theorem pairedStage20 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmean : 256 ≤ limits "vmean") (cap_candidate_vmean : 256 ≤ limits "candidate_vmean") (cap_vadd_2 : 256 ≤ limits "vadd_2") (cap_candidate_vadd_2 : 256 ≤ limits "candidate_vadd_2") (same0 : ∀ i, i < 256 → s.mem "vmean" i = t.mem "candidate_vmean" i) :
    ∃ a b, StageResult (model rest) limits original20.surfaceBody candidate20.surfaceBody written20 s t a b := by
  have left : original20.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original20.surfaceBody := rfl
  have right : candidate20.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate20.surfaceBody := rfl
  have sameWrite : written20=VeriTile.Triton.FP.FA4NativeNorm.Forward.written20 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage20 rest limits s t cap_vmean cap_candidate_vmean cap_vadd_2 cap_candidate_vadd_2 same0

#axiomsClean pairedStage20
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
