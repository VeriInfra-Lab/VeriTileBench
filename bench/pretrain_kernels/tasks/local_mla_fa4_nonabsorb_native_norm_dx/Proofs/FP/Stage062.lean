import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage062

namespace VeriTile.Triton.FP.FA4NativeNorm.InputGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written62 : RegionPair := ⟨"vto_copy_22","candidate_vto_copy_22",131072⟩

theorem pairedStage62 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vsoftmax : 131072 ≤ limits "vsoftmax") (cap_candidate_vsoftmax : 131072 ≤ limits "candidate_vsoftmax") (cap_vto_copy_22 : 131072 ≤ limits "vto_copy_22") (cap_candidate_vto_copy_22 : 131072 ≤ limits "candidate_vto_copy_22") (same0 : ∀ i, i < 131072 → s.mem "vsoftmax" i = t.mem "candidate_vsoftmax" i) :
    ∃ a b, StageResult (model rest) limits original62.surfaceBody candidate62.surfaceBody written62 s t a b := by
  have left : original62.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original62.surfaceBody := rfl
  have right : candidate62.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate62.surfaceBody := rfl
  have sameWrite : written62=VeriTile.Triton.FP.FA4NativeNorm.Forward.written62 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage62 rest limits s t cap_vsoftmax cap_candidate_vsoftmax cap_vto_copy_22 cap_candidate_vto_copy_22 same0

#axiomsClean pairedStage62
end
end VeriTile.Triton.FP.FA4NativeNorm.InputGradient
