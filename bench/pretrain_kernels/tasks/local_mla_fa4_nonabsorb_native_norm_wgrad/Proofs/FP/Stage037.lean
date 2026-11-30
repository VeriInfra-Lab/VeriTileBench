import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage037

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written37 : RegionPair := ⟨"vsub","candidate_vsub",65536⟩

theorem pairedStage37 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_11 : 65536 ≤ limits "vmul_11") (cap_vmul_12 : 65536 ≤ limits "vmul_12") (cap_candidate_vmul_11 : 65536 ≤ limits "candidate_vmul_11") (cap_candidate_vmul_12 : 65536 ≤ limits "candidate_vmul_12") (cap_vsub : 65536 ≤ limits "vsub") (cap_candidate_vsub : 65536 ≤ limits "candidate_vsub") (same0 : ∀ i, i < 65536 → s.mem "vmul_11" i = t.mem "candidate_vmul_11" i) (same1 : ∀ i, i < 65536 → s.mem "vmul_12" i = t.mem "candidate_vmul_12" i) :
    ∃ a b, StageResult (model rest) limits original37.surfaceBody candidate37.surfaceBody written37 s t a b := by
  have left : original37.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original37.surfaceBody := rfl
  have right : candidate37.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate37.surfaceBody := rfl
  have sameWrite : written37=VeriTile.Triton.FP.FA4NativeNorm.Forward.written37 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage37 rest limits s t cap_vmul_11 cap_vmul_12 cap_candidate_vmul_11 cap_candidate_vmul_12 cap_vsub cap_candidate_vsub same0 same1

#axiomsClean pairedStage37
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
