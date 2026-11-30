import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage060

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written60 : RegionPair := ⟨"vmasked_fill_2","candidate_vmasked_fill_2",131072⟩

theorem pairedStage60 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vgt : 16384 ≤ limits "vgt") (cap_vmul_19 : 131072 ≤ limits "vmul_19") (cap_candidate_vgt : 16384 ≤ limits "candidate_vgt") (cap_candidate_vmul_19 : 131072 ≤ limits "candidate_vmul_19") (cap_vmasked_fill_2 : 131072 ≤ limits "vmasked_fill_2") (cap_candidate_vmasked_fill_2 : 131072 ≤ limits "candidate_vmasked_fill_2") (same0 : ∀ i, i < 16384 → s.mem "vgt" i = t.mem "candidate_vgt" i) (same1 : ∀ i, i < 131072 → s.mem "vmul_19" i = t.mem "candidate_vmul_19" i) :
    ∃ a b, StageResult (model rest) limits original60.surfaceBody candidate60.surfaceBody written60 s t a b := by
  have left : original60.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original60.surfaceBody := rfl
  have right : candidate60.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate60.surfaceBody := rfl
  have sameWrite : written60=VeriTile.Triton.FP.FA4NativeNorm.Forward.written60 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage60 rest limits s t cap_vgt cap_vmul_19 cap_candidate_vgt cap_candidate_vmul_19 cap_vmasked_fill_2 cap_candidate_vmasked_fill_2 same0 same1

#axiomsClean pairedStage60
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
