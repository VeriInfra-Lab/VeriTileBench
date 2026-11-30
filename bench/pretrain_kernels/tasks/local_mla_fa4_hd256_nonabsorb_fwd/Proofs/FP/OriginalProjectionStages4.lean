import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionTailTrace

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
attribute [local irreducible] List.finRange TileShape.allIndices runOriginal8 runOriginal9

theorem original_projection_step_08 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ b r) (s7 : State Word)
    (words7 : MemoryAs s7 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_input0_7 : MemoryAs s7 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter6_7 : MemoryAs s7 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_vmul_7 : MemoryAs s7 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_vadd_7 : MemoryAs s7 "vadd" 256 (fun i => fp one32))
    (keep_vmul_2_7 : MemoryAs s7 "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_vmul_3_7 : MemoryAs s7 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_vadd_1_7 : MemoryAs s7 "vadd_1" 256 (fun i => fp one32))
    : ∃ s8, Trace (projectionModel primitive) b original8.surfaceBody s7 s8 ∧
      MemoryAs s8 "vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s8 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s8 "vadd" 256 (fun i => fp one32) ∧
      MemoryAs s8 "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s8 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s8 "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s8 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) := by
  let s8 := (runOriginal8 primitive 1048576 s7).val
  have trace8 : Trace (projectionModel primitive) b original8.surfaceBody s7 s8 :=
    trace_output_weights primitive b s7 (fit "parameter6" 1048576 (by simp [originalProjectionPorts]))
      (fit "vmul_6" 1048576 (by simp [originalProjectionPorts]))
  have frame8 : ∀ (x : RegionName) (off : Nat), x≠"vmul_6" ∨ 1048576≤off → s8.mem x off=s7.mem x off :=
    frameOriginal8 primitive 1048576 s7
  have words8 : MemoryAs s8 "vmul_6" 1048576 (fun i => fp zero32) := by
    intro i inside
    exact zero_projectionOriginal primitive 1048576 s7 (Nat.le_refl _) keep_parameter6_7 i inside
  have keep_input0_8 : MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame8 (by decide) keep_input0_7
  have keep_vmul_8 : MemoryAs s8 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame8 (by decide) keep_vmul_7
  have keep_vadd_8 : MemoryAs s8 "vadd" 256 (fun i => fp one32) :=
    memory_preserve frame8 (by decide) keep_vadd_7
  have keep_vmul_2_8 : MemoryAs s8 "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame8 (by decide) keep_vmul_2_7
  have keep_vmul_3_8 : MemoryAs s8 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame8 (by decide) keep_vmul_3_7
  have keep_vadd_1_8 : MemoryAs s8 "vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame8 (by decide) keep_vadd_1_7
  have keep_vmul_5_8 : MemoryAs s8 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame8 (by decide) words7
  exact ⟨s8, trace8, words8, keep_input0_8, keep_vmul_8, keep_vadd_8, keep_vmul_2_8, keep_vmul_3_8, keep_vadd_1_8, keep_vmul_5_8⟩

#axiomsClean original_projection_step_08

theorem original_projection_step_09 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ b r) (s8 : State Word)
    (words8 : MemoryAs s8 "vmul_6" 1048576 (fun i => fp zero32))
    (keep_input0_8 : MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vmul_8 : MemoryAs s8 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_vadd_8 : MemoryAs s8 "vadd" 256 (fun i => fp one32))
    (keep_vmul_2_8 : MemoryAs s8 "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_vmul_3_8 : MemoryAs s8 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_vadd_1_8 : MemoryAs s8 "vadd_1" 256 (fun i => fp one32))
    (keep_vmul_5_8 : MemoryAs s8 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    : ∃ s9, Trace (NonAbsorbWideScore.model primitive) b original9.surfaceBody s8 s9 ∧
      MemoryAs s9 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s9 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s9 "vadd" 256 (fun i => fp one32) ∧
      MemoryAs s9 "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s9 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s9 "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s9 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s9 "vmul_6" 1048576 (fun i => fp zero32) := by
  let s9 := (runOriginal9 primitive 131072 s8).val
  have trace9 : Trace (NonAbsorbWideScore.model primitive) b original9.surfaceBody s8 s9 :=
    trace_token_cast primitive b s8 (fit "vmul" 131072 (by simp [originalProjectionPorts]))
      (fit "vto_copy" 131072 (by simp [originalProjectionPorts]))
  have frame9 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy" ∨ 131072≤off → s9.mem x off=s8.mem x off :=
    frameOriginal9 primitive 131072 s8
  have words9 : MemoryAs s9 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) := stageWordsOriginal9 primitive 131072 s8 (Nat.le_refl _) keep_vmul_8
  have keep_input0_9 : MemoryAs s9 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame9 (by decide) keep_input0_8
  have keep_vadd_9 : MemoryAs s9 "vadd" 256 (fun i => fp one32) :=
    memory_preserve frame9 (by decide) keep_vadd_8
  have keep_vmul_2_9 : MemoryAs s9 "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame9 (by decide) keep_vmul_2_8
  have keep_vmul_3_9 : MemoryAs s9 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame9 (by decide) keep_vmul_3_8
  have keep_vadd_1_9 : MemoryAs s9 "vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame9 (by decide) keep_vadd_1_8
  have keep_vmul_5_9 : MemoryAs s9 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame9 (by decide) keep_vmul_5_8
  have keep_vmul_6_9 : MemoryAs s9 "vmul_6" 1048576 (fun i => fp zero32) :=
    memory_preserve frame9 (by decide) words8
  exact ⟨s9, trace9, words9, keep_input0_9, keep_vadd_9, keep_vmul_2_9, keep_vmul_3_9, keep_vadd_1_9, keep_vmul_5_9, keep_vmul_6_9⟩

#axiomsClean original_projection_step_09


end
end VeriTile.Triton.FP.HD256NonAbsorbScore
