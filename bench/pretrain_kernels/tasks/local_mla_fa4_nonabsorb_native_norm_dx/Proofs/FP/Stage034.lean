import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage034

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written34 : RegionPair := ⟨"vto_copy_19","candidate_vto_copy_19",65536⟩

theorem pairedStage34 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vmul_10 : 65536 ≤ limits "vmul_10") (cap_candidate_vmul_10 : 65536 ≤ limits "candidate_vmul_10") (cap_vto_copy_19 : 65536 ≤ limits "vto_copy_19") (cap_candidate_vto_copy_19 : 65536 ≤ limits "candidate_vto_copy_19") (same0 : ∀ i, i < 65536 → s.mem "vmul_10" i = t.mem "candidate_vmul_10" i) :
    ∃ a b, StageResult (model rest) limits original34.surfaceBody candidate34.surfaceBody written34 s t a b := by
  have left : original34.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original34.surfaceBody := rfl
  have right : candidate34.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate34.surfaceBody := rfl
  have sameWrite : written34=VeriTile.Triton.FP.FA4NativeNorm.Forward.written34 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage34 rest limits s t cap_vmul_10 cap_candidate_vmul_10 cap_vto_copy_19 cap_candidate_vto_copy_19 same0

#axiomsClean pairedStage34
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
