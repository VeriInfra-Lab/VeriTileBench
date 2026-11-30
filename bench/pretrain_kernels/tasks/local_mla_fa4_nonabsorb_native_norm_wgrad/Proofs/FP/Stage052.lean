import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Stage052

namespace VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

def written52 : RegionPair := ⟨"vcat_3","candidate_vcat_3",393216⟩

theorem pairedStage52 (rest : Algebra Word) (limits : RegionName→Nat) (s t : State Word)
    (cap_vbmm : 262144 ≤ limits "vbmm") (cap_vcat_1 : 16384 ≤ limits "vcat_1") (cap_candidate_vbmm : 262144 ≤ limits "candidate_vbmm") (cap_candidate_vcat_1 : 16384 ≤ limits "candidate_vcat_1") (cap_vcat_3 : 393216 ≤ limits "vcat_3") (cap_candidate_vcat_3 : 393216 ≤ limits "candidate_vcat_3") (same0 : ∀ i, i < 262144 → s.mem "vbmm" i = t.mem "candidate_vbmm" i) (same1 : ∀ i, i < 16384 → s.mem "vcat_1" i = t.mem "candidate_vcat_1" i) :
    ∃ a b, StageResult (model rest) limits original52.surfaceBody candidate52.surfaceBody written52 s t a b := by
  have left : original52.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.original52.surfaceBody := rfl
  have right : candidate52.surfaceBody=VeriTile.Triton.FP.FA4NativeNorm.Forward.candidate52.surfaceBody := rfl
  have sameWrite : written52=VeriTile.Triton.FP.FA4NativeNorm.Forward.written52 := rfl
  simpa only [left,right,sameWrite] using VeriTile.Triton.FP.FA4NativeNorm.Forward.pairedStage52 rest limits s t cap_vbmm cap_vcat_1 cap_candidate_vbmm cap_candidate_vcat_1 cap_vcat_3 cap_candidate_vcat_3 same0 same1

#axiomsClean pairedStage52
end
end VeriTile.Triton.FP.FA4NativeNorm.WeightGradient
