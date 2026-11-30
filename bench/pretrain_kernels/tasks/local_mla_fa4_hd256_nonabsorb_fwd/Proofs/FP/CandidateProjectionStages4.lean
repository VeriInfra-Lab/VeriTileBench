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

attribute [local irreducible] runCandidate8 runCandidate9

theorem candidate_projection_step_8 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s7 : State Word)
    (words7 : MemoryAs s7 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_input0_7 : MemoryAs s7 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter6_7 : MemoryAs s7 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_7 : MemoryAs s7 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_7 : MemoryAs s7 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_7 : MemoryAs s7 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_7 : MemoryAs s7 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_candidate_vadd_1_7 : MemoryAs s7 "candidate_vadd_1" 256 (fun i => fp one32)) :
    ∃ s8, Trace (projectionModel primitive) b candidate8.surfaceBody s7 s8 ∧
      MemoryAs s8 "candidate_vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s8 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s8 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s8 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s8 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s8 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s8 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) := by
  let s8 := (runCandidate8 primitive 1048576 s7).val
  have trace8 : Trace (projectionModel primitive) b candidate8.surfaceBody s7 s8 :=
    trace_candidate_projection_8 primitive b s7
      (fit "parameter6" 1048576 (by simp [candidateProjectionPorts]))
      (fit "candidate_vmul_6" 1048576 (by simp [candidateProjectionPorts]))
  have frame8 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_6" ∨ 1048576≤off → s8.mem x off=s7.mem x off :=
    frameCandidate8 primitive 1048576 s7
  have words8 : MemoryAs s8 "candidate_vmul_6" 1048576 (fun i => fp zero32) := by
    intro i inside
    exact zero_projectionCandidate primitive 1048576 s7 (Nat.le_refl _) keep_parameter6_7 i inside
  have keep_input0_8 : MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame8 (by decide) keep_input0_7
  have keep_candidate_vmul_8 : MemoryAs s8 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame8 (by decide) keep_candidate_vmul_7
  have keep_candidate_vadd_8 : MemoryAs s8 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame8 (by decide) keep_candidate_vadd_7
  have keep_candidate_vmul_2_8 : MemoryAs s8 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame8 (by decide) keep_candidate_vmul_2_7
  have keep_candidate_vmul_3_8 : MemoryAs s8 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame8 (by decide) keep_candidate_vmul_3_7
  have keep_candidate_vadd_1_8 : MemoryAs s8 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame8 (by decide) keep_candidate_vadd_1_7
  have keep_candidate_vmul_5_8 : MemoryAs s8 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame8 (by decide) words7
  exact ⟨s8,trace8,words8,keep_input0_8,keep_candidate_vmul_8,keep_candidate_vadd_8,keep_candidate_vmul_2_8,keep_candidate_vmul_3_8,keep_candidate_vadd_1_8,keep_candidate_vmul_5_8⟩

#axiomsClean candidate_projection_step_8

theorem candidate_projection_step_9 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s8 : State Word)
    (words8 : MemoryAs s8 "candidate_vmul_6" 1048576 (fun i => fp zero32))
    (keep_input0_8 : MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vmul_8 : MemoryAs s8 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_8 : MemoryAs s8 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_8 : MemoryAs s8 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_8 : MemoryAs s8 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_candidate_vadd_1_8 : MemoryAs s8 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_candidate_vmul_5_8 : MemoryAs s8 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16))) :
    ∃ s9, Trace (NonAbsorbWideScore.model primitive) b candidate9.surfaceBody s8 s9 ∧
      MemoryAs s9 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s9 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s9 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s9 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s9 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s9 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s9 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s9 "candidate_vmul_6" 1048576 (fun i => fp zero32) := by
  let s9 := (runCandidate9 primitive 131072 s8).val
  have trace9 : Trace (NonAbsorbWideScore.model primitive) b candidate9.surfaceBody s8 s9 :=
    trace_candidate_projection_9 primitive b s8
      (fit "candidate_vmul" 131072 (by simp [candidateProjectionPorts]))
      (fit "candidate_vto_copy" 131072 (by simp [candidateProjectionPorts]))
  have frame9 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy" ∨ 131072≤off → s9.mem x off=s8.mem x off :=
    frameCandidate9 primitive 131072 s8
  have words9 : MemoryAs s9 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) := stageWordsCandidate9 primitive 131072 s8 (Nat.le_refl _) keep_candidate_vmul_8
  have keep_input0_9 : MemoryAs s9 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame9 (by decide) keep_input0_8
  have keep_candidate_vadd_9 : MemoryAs s9 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame9 (by decide) keep_candidate_vadd_8
  have keep_candidate_vmul_2_9 : MemoryAs s9 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame9 (by decide) keep_candidate_vmul_2_8
  have keep_candidate_vmul_3_9 : MemoryAs s9 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame9 (by decide) keep_candidate_vmul_3_8
  have keep_candidate_vadd_1_9 : MemoryAs s9 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame9 (by decide) keep_candidate_vadd_1_8
  have keep_candidate_vmul_5_9 : MemoryAs s9 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame9 (by decide) keep_candidate_vmul_5_8
  have keep_candidate_vmul_6_9 : MemoryAs s9 "candidate_vmul_6" 1048576 (fun i => fp zero32) :=
    memory_preserve frame9 (by decide) words8
  exact ⟨s9,trace9,words9,keep_input0_9,keep_candidate_vadd_9,keep_candidate_vmul_2_9,keep_candidate_vmul_3_9,keep_candidate_vadd_1_9,keep_candidate_vmul_5_9,keep_candidate_vmul_6_9⟩

#axiomsClean candidate_projection_step_9

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
