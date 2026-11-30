import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionInitial

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile Triton FP.Structural
open NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices runOriginal0 runOriginal1

theorem original_projection_step_00 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ b r) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32))
    : ∃ s0, Trace (NonAbsorbWideScore.model primitive) b original0.surfaceBody s s0 ∧
      MemoryAs s0 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s0 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s0 "parameter1" 256 (fun i=> fp zero32) ∧
      MemoryAs s0 "parameter2" 524288 (fun i=> fp (queryHeads i)) ∧
      MemoryAs s0 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s0 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s0 "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s0 "parameter6" 1048576 (fun i=> fp zero32) := by
  let s0 := (runOriginal0 primitive 131072 s).val
  have trace0 : Trace (NonAbsorbWideScore.model primitive) b original0.surfaceBody s s0 :=
    trace_first_scale primitive b s (fit "parameter0" 131072 (by simp [originalProjectionPorts]))
      (fit "vmul" 131072 (by simp [originalProjectionPorts]))
  have frame0 : ∀ (x : RegionName) (off : Nat), x≠"vmul" ∨ 131072≤off → s0.mem x off=s.mem x off :=
    frameOriginal0 primitive 131072 s
  have words0 : MemoryAs s0 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    original_first_scale_words primitive s mem_parameter0
  have keep_input0_0 : MemoryAs s0 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame0 (by decide) mem_input0
  have keep_parameter1_0 : MemoryAs s0 "parameter1" 256 (fun i=> fp zero32) :=
    memory_preserve frame0 (by decide) mem_parameter1
  have keep_parameter2_0 : MemoryAs s0 "parameter2" 524288 (fun i=> fp (queryHeads i)) :=
    memory_preserve frame0 (by decide) mem_parameter2
  have keep_parameter3_0 : MemoryAs s0 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame0 (by decide) mem_parameter3
  have keep_parameter4_0 : MemoryAs s0 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame0 (by decide) mem_parameter4
  have keep_parameter5_0 : MemoryAs s0 "parameter5" 917504 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame0 (by decide) mem_parameter5
  have keep_parameter6_0 : MemoryAs s0 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame0 (by decide) mem_parameter6
  exact ⟨s0, trace0, words0, keep_input0_0, keep_parameter1_0, keep_parameter2_0, keep_parameter3_0, keep_parameter4_0, keep_parameter5_0, keep_parameter6_0⟩

#axiomsClean original_projection_step_00

theorem original_projection_step_01 (primitive : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ b r) (s0 : State Word)
    (words0 : MemoryAs s0 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_input0_0 : MemoryAs s0 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter1_0 : MemoryAs s0 "parameter1" 256 (fun i=> fp zero32))
    (keep_parameter2_0 : MemoryAs s0 "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (keep_parameter3_0 : MemoryAs s0 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_0 : MemoryAs s0 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_0 : MemoryAs s0 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_0 : MemoryAs s0 "parameter6" 1048576 (fun i=> fp zero32))
    : ∃ s1, Trace (NonAbsorbWideScore.model primitive) b original1.surfaceBody s0 s1 ∧
      MemoryAs s1 "vmul_1" 256 (fun i => fp zero32) ∧
      MemoryAs s1 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s1 "parameter2" 524288 (fun i=> fp (queryHeads i)) ∧
      MemoryAs s1 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s1 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s1 "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s1 "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs s1 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) := by
  let s1 := (runOriginal1 primitive 256 s0).val
  have trace1 : Trace (NonAbsorbWideScore.model primitive) b original1.surfaceBody s0 s1 :=
    trace_second_scale primitive b s0 (fit "parameter1" 256 (by simp [originalProjectionPorts]))
      (fit "vmul_1" 256 (by simp [originalProjectionPorts]))
  have frame1 : ∀ (x : RegionName) (off : Nat), x≠"vmul_1" ∨ 256≤off → s1.mem x off=s0.mem x off :=
    frameOriginal1 primitive 256 s0
  have words1 : MemoryAs s1 "vmul_1" 256 (fun i => fp zero32) :=
    stageWordsOriginal1 primitive 256 s0 (Nat.le_refl _) keep_parameter1_0
  have keep_input0_1 : MemoryAs s1 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame1 (by decide) keep_input0_0
  have keep_parameter2_1 : MemoryAs s1 "parameter2" 524288 (fun i=> fp (queryHeads i)) :=
    memory_preserve frame1 (by decide) keep_parameter2_0
  have keep_parameter3_1 : MemoryAs s1 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame1 (by decide) keep_parameter3_0
  have keep_parameter4_1 : MemoryAs s1 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame1 (by decide) keep_parameter4_0
  have keep_parameter5_1 : MemoryAs s1 "parameter5" 917504 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame1 (by decide) keep_parameter5_0
  have keep_parameter6_1 : MemoryAs s1 "parameter6" 1048576 (fun i=> fp zero32) :=
    memory_preserve frame1 (by decide) keep_parameter6_0
  have keep_vmul_1 : MemoryAs s1 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame1 (by decide) words0
  exact ⟨s1, trace1, words1, keep_input0_1, keep_parameter2_1, keep_parameter3_1, keep_parameter4_1, keep_parameter5_1, keep_parameter6_1, keep_vmul_1⟩

#axiomsClean original_projection_step_01


end
end VeriTile.Triton.FP.HD256NonAbsorbScore
