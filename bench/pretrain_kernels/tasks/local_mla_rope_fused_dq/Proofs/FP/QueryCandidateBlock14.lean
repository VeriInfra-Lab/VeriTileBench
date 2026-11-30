import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate14
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate15
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate16
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

def candidateBlock14 :=
  candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody

theorem run_candidate_block14 (rest : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b candidateBlock14 s t ∧ t.mem "input0" 0=s.mem "input0" 0 := by
  let t14 := runCandidate14 rest 12288 s
  have trace14 : Trace (model rest) b candidate14.surfaceBody s t14.val := by
    rw [←widthCandidate14_exact]
    exact ⟨t14.property,safeCandidate14 rest 12288 s b (fits "input0" 196608 (by decide)) (fits "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fits "candidate_vmul_13" 12288 (by decide))⟩
  let t15 := runCandidate15 rest 12288 t14.val
  have trace15 : Trace (model rest) b candidate15.surfaceBody t14.val t15.val := by
    rw [←widthCandidate15_exact]
    exact ⟨t15.property,safeCandidate15 rest 12288 t14.val b (fits "input0" 196608 (by decide)) (fits "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fits "candidate_vmul_14" 12288 (by decide))⟩
  let t16 := runCandidate16 rest 12288 t15.val
  have trace16 : Trace (model rest) b candidate16.surfaceBody t15.val t16.val := by
    rw [←widthCandidate16_exact]
    exact ⟨t16.property,safeCandidate16 rest 12288 t15.val b (fits "input0" 196608 (by decide)) (by decide) (fits "candidate_vneg" 12288 (by decide))⟩
  refine ⟨t16.val,trace14.concat (trace15.concat (trace16)),?_⟩
  rw [frameCandidate16 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameCandidate15 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameCandidate14 _ _ _ "input0" 0 (Or.inl (by decide))]

#axiomsClean run_candidate_block14

end
end VeriTile.Triton.FP.MLARotary.QueryGradient
