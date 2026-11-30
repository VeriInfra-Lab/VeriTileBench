import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage022

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written22 : RegionPair := ⟨"vmul_7","candidate_vmul_7",65536⟩

theorem pairedStage22 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vto_copy_16 : 65536 ≤ limits "vto_copy_16") (cap_vrsqrt : 256 ≤ limits "vrsqrt") (cap_candidate_vto_copy_16 : 65536 ≤ limits "candidate_vto_copy_16") (cap_candidate_vrsqrt : 256 ≤ limits "candidate_vrsqrt") (cap_vmul_7 : 65536 ≤ limits "vmul_7") (cap_candidate_vmul_7 : 65536 ≤ limits "candidate_vmul_7") (same0 : ∀ i, i < 65536 → s.mem "vto_copy_16" i = t.mem "candidate_vto_copy_16" i) (same1 : ∀ i, i < 256 → s.mem "vrsqrt" i = t.mem "candidate_vrsqrt" i) :
    ∃ a b, StageResult (model rest) limits original22.surfaceBody candidate22.surfaceBody written22 s t a b := by
  have left : original22.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original22.surfaceBody := rfl
  have right : candidate22.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate22.surfaceBody := rfl
  have sameWrite : written22=VeriTile.Triton.FP.FA4NativeNorm.Forward.written22 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage22 rest limits s t cap_vto_copy_16 cap_vrsqrt cap_candidate_vto_copy_16 cap_candidate_vrsqrt cap_vmul_7 cap_candidate_vmul_7 same0 same1

#axiomsClean pairedStage22
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
