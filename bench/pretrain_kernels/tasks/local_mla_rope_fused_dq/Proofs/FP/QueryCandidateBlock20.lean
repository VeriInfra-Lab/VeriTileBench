import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate20
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate21
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate22
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate23
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

def candidateBlock20 :=
  candidate20.surfaceBody ++ candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody

theorem run_candidate_block20 (rest : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b candidateBlock20 s t ∧ t.mem "input0" 0=s.mem "input0" 0 := by
  let t20 := runCandidate20 rest 12288 s
  have trace20 : Trace (model rest) b candidate20.surfaceBody s t20.val := by
    rw [←widthCandidate20_exact]
    exact ⟨t20.property,safeCandidate20 rest 12288 s b (fits "candidate_vmul_13" 12288 (by decide)) (fits "candidate_vmul_16" 12288 (by decide)) (by decide) (fits "candidate_vadd_3" 12288 (by decide))⟩
  let t21 := runCandidate21 rest 24576 t20.val
  have trace21 : Trace (model rest) b candidate21.surfaceBody t20.val t21.val := by
    rw [←widthCandidate21_exact]
    exact ⟨t21.property,safeCandidate21 rest 24576 t20.val b (fits "candidate_vadd_2" 12288 (by decide)) (by decide) (fits "candidate_vslice_backward" 24576 (by decide))⟩
  let t22 := runCandidate22 rest 24576 t21.val
  have trace22 : Trace (model rest) b candidate22.surfaceBody t21.val t22.val := by
    rw [←widthCandidate22_exact]
    exact ⟨t22.property,safeCandidate22 rest 24576 t21.val b (fits "candidate_vadd_3" 12288 (by decide)) (by decide) (fits "candidate_vslice_backward_1" 24576 (by decide))⟩
  let t23 := runCandidate23 rest 24576 t22.val
  have trace23 : Trace (model rest) b candidate23.surfaceBody t22.val t23.val := by
    rw [←widthCandidate23_exact]
    exact ⟨t23.property,safeCandidate23 rest 24576 t22.val b (fits "candidate_vslice_backward" 24576 (by decide)) (fits "candidate_vslice_backward_1" 24576 (by decide)) (by decide) (fits "candidate_vadd_4" 24576 (by decide))⟩
  refine ⟨t23.val,trace20.concat (trace21.concat (trace22.concat (trace23))),?_⟩
  rw [frameCandidate23 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameCandidate22 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameCandidate21 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameCandidate20 _ _ _ "input0" 0 (Or.inl (by decide))]

#axiomsClean run_candidate_block20

end
end VeriTile.Triton.FP.MLARotary.QueryGradient
