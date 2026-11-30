import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate17
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate18
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryGradientCandidate19
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

def candidateBlock17 :=
  candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody

theorem run_candidate_block17 (rest : Algebra Word) (b : RegionName→Nat) (fits : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b candidateBlock17 s t ∧ t.mem "input0" 0=s.mem "input0" 0 := by
  let t17 := runCandidate17 rest 12288 s
  have trace17 : Trace (model rest) b candidate17.surfaceBody s t17.val := by
    rw [←widthCandidate17_exact]
    exact ⟨t17.property,safeCandidate17 rest 12288 s b (fits "candidate_vneg" 12288 (by decide)) (fits "candidate_vto_copy_2" 1024 (by decide)) (by decide) (fits "candidate_vmul_15" 12288 (by decide))⟩
  let t18 := runCandidate18 rest 12288 t17.val
  have trace18 : Trace (model rest) b candidate18.surfaceBody t17.val t18.val := by
    rw [←widthCandidate18_exact]
    exact ⟨t18.property,safeCandidate18 rest 12288 t17.val b (fits "candidate_vmul_14" 12288 (by decide)) (fits "candidate_vmul_15" 12288 (by decide)) (by decide) (fits "candidate_vadd_2" 12288 (by decide))⟩
  let t19 := runCandidate19 rest 12288 t18.val
  have trace19 : Trace (model rest) b candidate19.surfaceBody t18.val t19.val := by
    rw [←widthCandidate19_exact]
    exact ⟨t19.property,safeCandidate19 rest 12288 t18.val b (fits "input0" 196608 (by decide)) (fits "candidate_vto_copy_1" 1024 (by decide)) (by decide) (fits "candidate_vmul_16" 12288 (by decide))⟩
  refine ⟨t19.val,trace17.concat (trace18.concat (trace19)),?_⟩
  rw [frameCandidate19 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameCandidate18 _ _ _ "input0" 0 (Or.inl (by decide))]
  rw [frameCandidate17 _ _ _ "input0" 0 (Or.inl (by decide))]

#axiomsClean run_candidate_block17

end
end VeriTile.Triton.FP.MLARotary.QueryGradient
