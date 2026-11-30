import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionTrace

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] runCandidate2 runCandidate3

theorem candidate_projection_step_2 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s1 : State Word)
    (words1 : MemoryAs s1 "candidate_vmul_1" 256 (fun i => fp zero32))
    (keep_input0_1 : MemoryAs s1 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter2_1 : MemoryAs s1 "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (keep_parameter3_1 : MemoryAs s1 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_1 : MemoryAs s1 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_1 : MemoryAs s1 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_1 : MemoryAs s1 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_1 : MemoryAs s1 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale))) :
    ∃ s2, Trace (NonAbsorbWideScore.model primitive) b candidate2.surfaceBody s1 s2 ∧
      MemoryAs s2 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s2 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s2 "parameter2" 524288 (fun i=> fp (queryHeads i)) ∧
      MemoryAs s2 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s2 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s2 "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s2 "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs s2 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) := by
  let s2 := (runCandidate2 primitive 256 s1).val
  have trace2 : Trace (NonAbsorbWideScore.model primitive) b candidate2.surfaceBody s1 s2 :=
    trace_candidate_projection_2 primitive b s1
      (fit "candidate_vmul_1" 256 (by simp [candidateProjectionPorts]))
      (fit "candidate_vadd" 256 (by simp [candidateProjectionPorts]))
  have frame2 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd" ∨ 256≤off → s2.mem x off=s1.mem x off :=
    frameCandidate2 primitive 256 s1
  have words2 : MemoryAs s2 "candidate_vadd" 256 (fun i => fp one32) := stageWordsCandidate2 primitive 256 s1 (Nat.le_refl _) words1
  have keep_input0_2 : MemoryAs s2 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame2 (by decide) keep_input0_1
  have keep_parameter2_2 : MemoryAs s2 "parameter2" 524288 (fun i=> fp (queryHeads i)) :=
    memory_preserve frame2 (by decide) keep_parameter2_1
  have keep_parameter3_2 : MemoryAs s2 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame2 (by decide) keep_parameter3_1
  have keep_parameter4_2 : MemoryAs s2 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame2 (by decide) keep_parameter4_1
  have keep_parameter5_2 : MemoryAs s2 "parameter5" 917504 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame2 (by decide) keep_parameter5_1
  have keep_parameter6_2 : MemoryAs s2 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame2 (by decide) keep_parameter6_1
  have keep_candidate_vmul_2 : MemoryAs s2 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame2 (by decide) keep_candidate_vmul_1
  exact ⟨s2,trace2,words2,keep_input0_2,keep_parameter2_2,keep_parameter3_2,keep_parameter4_2,keep_parameter5_2,keep_parameter6_2,keep_candidate_vmul_2⟩

#axiomsClean candidate_projection_step_2

theorem candidate_projection_step_3 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s2 : State Word)
    (words2 : MemoryAs s2 "candidate_vadd" 256 (fun i => fp one32))
    (keep_input0_2 : MemoryAs s2 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter2_2 : MemoryAs s2 "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (keep_parameter3_2 : MemoryAs s2 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_2 : MemoryAs s2 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_2 : MemoryAs s2 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_2 : MemoryAs s2 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_2 : MemoryAs s2 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale))) :
    ∃ s3, Trace (projectionModel primitive) b candidate3.surfaceBody s2 s3 ∧
      MemoryAs s3 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s3 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s3 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s3 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s3 "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s3 "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs s3 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s3 "candidate_vadd" 256 (fun i => fp one32) := by
  let s3 := (runCandidate3 primitive 524288 s2).val
  have trace3 : Trace (projectionModel primitive) b candidate3.surfaceBody s2 s3 :=
    trace_candidate_projection_3 primitive b s2
      (fit "parameter2" 524288 (by simp [candidateProjectionPorts]))
      (fit "candidate_vmul_2" 524288 (by simp [candidateProjectionPorts]))
  have frame3 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_2" ∨ 524288≤off → s3.mem x off=s2.mem x off :=
    frameCandidate3 primitive 524288 s2
  have words3 : MemoryAs s3 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) := stageWordsCandidate3 primitive 524288 s2 (Nat.le_refl _) keep_parameter2_2
  have keep_input0_3 : MemoryAs s3 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame3 (by decide) keep_input0_2
  have keep_parameter3_3 : MemoryAs s3 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame3 (by decide) keep_parameter3_2
  have keep_parameter4_3 : MemoryAs s3 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame3 (by decide) keep_parameter4_2
  have keep_parameter5_3 : MemoryAs s3 "parameter5" 917504 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame3 (by decide) keep_parameter5_2
  have keep_parameter6_3 : MemoryAs s3 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame3 (by decide) keep_parameter6_2
  have keep_candidate_vmul_3 : MemoryAs s3 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame3 (by decide) keep_candidate_vmul_2
  have keep_candidate_vadd_3 : MemoryAs s3 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame3 (by decide) words2
  exact ⟨s3,trace3,words3,keep_input0_3,keep_parameter3_3,keep_parameter4_3,keep_parameter5_3,keep_parameter6_3,keep_candidate_vmul_3,keep_candidate_vadd_3⟩

#axiomsClean candidate_projection_step_3

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
