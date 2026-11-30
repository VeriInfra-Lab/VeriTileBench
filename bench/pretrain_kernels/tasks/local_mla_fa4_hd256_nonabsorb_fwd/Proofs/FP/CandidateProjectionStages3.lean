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

attribute [local irreducible] runCandidate6 runCandidate7

theorem candidate_projection_step_6 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s5 : State Word)
    (words5 : MemoryAs s5 "candidate_vmul_4" 256 (fun i => fp zero32))
    (keep_input0_5 : MemoryAs s5 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter5_5 : MemoryAs s5 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_5 : MemoryAs s5 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_5 : MemoryAs s5 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_5 : MemoryAs s5 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_5 : MemoryAs s5 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_5 : MemoryAs s5 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale))) :
    ∃ s6, Trace (NonAbsorbWideScore.model primitive) b candidate6.surfaceBody s5 s6 ∧
      MemoryAs s6 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s6 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s6 "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s6 "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs s6 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s6 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s6 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s6 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) := by
  let s6 := (runCandidate6 primitive 256 s5).val
  have trace6 : Trace (NonAbsorbWideScore.model primitive) b candidate6.surfaceBody s5 s6 :=
    trace_candidate_projection_6 primitive b s5
      (fit "candidate_vmul_4" 256 (by simp [candidateProjectionPorts]))
      (fit "candidate_vadd_1" 256 (by simp [candidateProjectionPorts]))
  have frame6 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd_1" ∨ 256≤off → s6.mem x off=s5.mem x off :=
    frameCandidate6 primitive 256 s5
  have words6 : MemoryAs s6 "candidate_vadd_1" 256 (fun i => fp one32) := stageWordsCandidate6 primitive 256 s5 (Nat.le_refl _) words5
  have keep_input0_6 : MemoryAs s6 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame6 (by decide) keep_input0_5
  have keep_parameter5_6 : MemoryAs s6 "parameter5" 917504 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame6 (by decide) keep_parameter5_5
  have keep_parameter6_6 : MemoryAs s6 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame6 (by decide) keep_parameter6_5
  have keep_candidate_vmul_6 : MemoryAs s6 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame6 (by decide) keep_candidate_vmul_5
  have keep_candidate_vadd_6 : MemoryAs s6 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame6 (by decide) keep_candidate_vadd_5
  have keep_candidate_vmul_2_6 : MemoryAs s6 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame6 (by decide) keep_candidate_vmul_2_5
  have keep_candidate_vmul_3_6 : MemoryAs s6 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame6 (by decide) keep_candidate_vmul_3_5
  exact ⟨s6,trace6,words6,keep_input0_6,keep_parameter5_6,keep_parameter6_6,keep_candidate_vmul_6,keep_candidate_vadd_6,keep_candidate_vmul_2_6,keep_candidate_vmul_3_6⟩

#axiomsClean candidate_projection_step_6

theorem candidate_projection_step_7 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s6 : State Word)
    (words6 : MemoryAs s6 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_input0_6 : MemoryAs s6 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter5_6 : MemoryAs s6 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_6 : MemoryAs s6 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_6 : MemoryAs s6 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_6 : MemoryAs s6 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_6 : MemoryAs s6 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_6 : MemoryAs s6 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale))) :
    ∃ s7, Trace (projectionModel primitive) b candidate7.surfaceBody s6 s7 ∧
      MemoryAs s7 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s7 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s7 "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs s7 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s7 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s7 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s7 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s7 "candidate_vadd_1" 256 (fun i => fp one32) := by
  let s7 := (runCandidate7 primitive 917504 s6).val
  have trace7 : Trace (projectionModel primitive) b candidate7.surfaceBody s6 s7 :=
    trace_candidate_projection_7 primitive b s6
      (fit "parameter5" 917504 (by simp [candidateProjectionPorts]))
      (fit "candidate_vmul_5" 917504 (by simp [candidateProjectionPorts]))
  have frame7 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_5" ∨ 917504≤off → s7.mem x off=s6.mem x off :=
    frameCandidate7 primitive 917504 s6
  have words7 : MemoryAs s7 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) := stageWordsCandidate7 primitive 917504 s6 (Nat.le_refl _) keep_parameter5_6
  have keep_input0_7 : MemoryAs s7 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame7 (by decide) keep_input0_6
  have keep_parameter6_7 : MemoryAs s7 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame7 (by decide) keep_parameter6_6
  have keep_candidate_vmul_7 : MemoryAs s7 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame7 (by decide) keep_candidate_vmul_6
  have keep_candidate_vadd_7 : MemoryAs s7 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame7 (by decide) keep_candidate_vadd_6
  have keep_candidate_vmul_2_7 : MemoryAs s7 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame7 (by decide) keep_candidate_vmul_2_6
  have keep_candidate_vmul_3_7 : MemoryAs s7 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame7 (by decide) keep_candidate_vmul_3_6
  have keep_candidate_vadd_1_7 : MemoryAs s7 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame7 (by decide) words6
  exact ⟨s7,trace7,words7,keep_input0_7,keep_parameter6_7,keep_candidate_vmul_7,keep_candidate_vadd_7,keep_candidate_vmul_2_7,keep_candidate_vmul_3_7,keep_candidate_vadd_1_7⟩

#axiomsClean candidate_projection_step_7

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
