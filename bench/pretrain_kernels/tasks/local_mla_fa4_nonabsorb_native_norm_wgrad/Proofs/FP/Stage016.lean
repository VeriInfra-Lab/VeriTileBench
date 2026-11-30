import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage016

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written16 : RegionPair := ⟨"vmm","candidate_vmm",65536⟩

theorem pairedStage16 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_input0 : 131072 ≤ limits "input0") (cap_vto_copy : 131072 ≤ limits "vto_copy") (cap_candidate_vto_copy : 131072 ≤ limits "candidate_vto_copy") (cap_vmm : 65536 ≤ limits "vmm") (cap_candidate_vmm : 65536 ≤ limits "candidate_vmm") (same0 : ∀ i, i < 131072 → s.mem "input0" i = t.mem "input0" i) (same1 : ∀ i, i < 131072 → s.mem "vto_copy" i = t.mem "candidate_vto_copy" i) :
    ∃ a b, StageResult (model rest) limits original16.surfaceBody candidate16.surfaceBody written16 s t a b := by
  have left : original16.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original16.surfaceBody := rfl
  have right : candidate16.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate16.surfaceBody := rfl
  have sameWrite : written16=VeriTile.Triton.FP.FA4NativeNorm.Forward.written16 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage16 rest limits s t cap_input0 cap_vto_copy cap_candidate_vto_copy cap_vmm cap_candidate_vmm same0 same1

#axiomsClean pairedStage16
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
