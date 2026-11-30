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

attribute [local irreducible] runCandidate4 runCandidate5

theorem candidate_projection_step_4 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s3 : State Word)
    (words3 : MemoryAs s3 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_input0_3 : MemoryAs s3 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter3_3 : MemoryAs s3 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_3 : MemoryAs s3 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_3 : MemoryAs s3 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_3 : MemoryAs s3 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_3 : MemoryAs s3 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_3 : MemoryAs s3 "candidate_vadd" 256 (fun i => fp one32)) :
    ∃ s4, Trace (NonAbsorbWideScore.model primitive) b candidate4.surfaceBody s3 s4 ∧
      MemoryAs s4 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s4 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s4 "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s4 "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs s4 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s4 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s4 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) := by
  let s4 := (runCandidate4 primitive 163840 s3).val
  have trace4 : Trace (NonAbsorbWideScore.model primitive) b candidate4.surfaceBody s3 s4 :=
    trace_candidate_projection_4 primitive b s3
      (fit "parameter3" 163840 (by simp [candidateProjectionPorts]))
      (fit "candidate_vmul_3" 163840 (by simp [candidateProjectionPorts]))
  have frame4 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_3" ∨ 163840≤off → s4.mem x off=s3.mem x off :=
    frameCandidate4 primitive 163840 s3
  have words4 : MemoryAs s4 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) := stageWordsCandidate4 primitive 163840 s3 (Nat.le_refl _) keep_parameter3_3
  have keep_input0_4 : MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame4 (by decide) keep_input0_3
  have keep_parameter4_4 : MemoryAs s4 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame4 (by decide) keep_parameter4_3
  have keep_parameter5_4 : MemoryAs s4 "parameter5" 917504 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame4 (by decide) keep_parameter5_3
  have keep_parameter6_4 : MemoryAs s4 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame4 (by decide) keep_parameter6_3
  have keep_candidate_vmul_4 : MemoryAs s4 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame4 (by decide) keep_candidate_vmul_3
  have keep_candidate_vadd_4 : MemoryAs s4 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame4 (by decide) keep_candidate_vadd_3
  have keep_candidate_vmul_2_4 : MemoryAs s4 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame4 (by decide) words3
  exact ⟨s4,trace4,words4,keep_input0_4,keep_parameter4_4,keep_parameter5_4,keep_parameter6_4,keep_candidate_vmul_4,keep_candidate_vadd_4,keep_candidate_vmul_2_4⟩

#axiomsClean candidate_projection_step_4

theorem candidate_projection_step_5 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s4 : State Word)
    (words4 : MemoryAs s4 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_input0_4 : MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter4_4 : MemoryAs s4 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_4 : MemoryAs s4 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_4 : MemoryAs s4 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_4 : MemoryAs s4 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_4 : MemoryAs s4 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_4 : MemoryAs s4 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16))) :
    ∃ s5, Trace (NonAbsorbWideScore.model primitive) b candidate5.surfaceBody s4 s5 ∧
      MemoryAs s5 "candidate_vmul_4" 256 (fun i => fp zero32) ∧
      MemoryAs s5 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s5 "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s5 "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs s5 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s5 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s5 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s5 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) := by
  let s5 := (runCandidate5 primitive 256 s4).val
  have trace5 : Trace (NonAbsorbWideScore.model primitive) b candidate5.surfaceBody s4 s5 :=
    trace_candidate_projection_5 primitive b s4
      (fit "parameter4" 256 (by simp [candidateProjectionPorts]))
      (fit "candidate_vmul_4" 256 (by simp [candidateProjectionPorts]))
  have frame5 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_4" ∨ 256≤off → s5.mem x off=s4.mem x off :=
    frameCandidate5 primitive 256 s4
  have words5 : MemoryAs s5 "candidate_vmul_4" 256 (fun i => fp zero32) := stageWordsCandidate5 primitive 256 s4 (Nat.le_refl _) keep_parameter4_4
  have keep_input0_5 : MemoryAs s5 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame5 (by decide) keep_input0_4
  have keep_parameter5_5 : MemoryAs s5 "parameter5" 917504 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame5 (by decide) keep_parameter5_4
  have keep_parameter6_5 : MemoryAs s5 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame5 (by decide) keep_parameter6_4
  have keep_candidate_vmul_5 : MemoryAs s5 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame5 (by decide) keep_candidate_vmul_4
  have keep_candidate_vadd_5 : MemoryAs s5 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame5 (by decide) keep_candidate_vadd_4
  have keep_candidate_vmul_2_5 : MemoryAs s5 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame5 (by decide) keep_candidate_vmul_2_4
  have keep_candidate_vmul_3_5 : MemoryAs s5 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame5 (by decide) words4
  exact ⟨s5,trace5,words5,keep_input0_5,keep_parameter5_5,keep_parameter6_5,keep_candidate_vmul_5,keep_candidate_vadd_5,keep_candidate_vmul_2_5,keep_candidate_vmul_3_5⟩

#axiomsClean candidate_projection_step_5

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
