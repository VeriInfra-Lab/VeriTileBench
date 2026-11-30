import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionCapacity
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate0Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate1Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate2Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate3Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate4Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate5Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate6Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate7Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate8Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate9Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] runCandidate0 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_00_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s : State Word) (width : Nat) (fits : width ≤ 131072)
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    : ∃ s0, Trace (model (witnessRest rest)) b (widthCandidate0 width).surfaceBody s s0 ∧
      MemoryAs s0 "candidate_vmul" width (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmul" ∨ width ≤ i → s0.mem r i = s.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate0 primitive width s
  exact ⟨pack.val, ⟨pack.property, safeCandidate0 primitive width s b (fit "parameter0" 131072 (by decide)) fits (fits.trans (fit "candidate_vmul" 131072 (by decide)))⟩,
    stageWordsCandidate0 primitive width s fits mem_parameter0, frameCandidate0 primitive width s⟩

#axiomsClean candidate_projection_step_00_at

private theorem candidate_projection_step_00 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 393216 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 524288 (fun i=> fp zero32))
    : ∃ s0, Trace (model (witnessRest rest)) b
      candidate0.surfaceBody s s0 ∧
      MemoryAs s0 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s0 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s0 "parameter1" 256 (fun i=> fp zero32) ∧
      MemoryAs s0 "parameter2" 393216 (fun i=> fp (queryHeads i)) ∧
      MemoryAs s0 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s0 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s0 "parameter5" 524288 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s0 "parameter6" 524288 (fun i=> fp zero32) ∧
      ∀ i, s0.mem "parameter7" i = s.mem "parameter7" i := by
  obtain ⟨s0, trace0, words0, frame0⟩ :=
    candidate_projection_step_00_at rest b fit s 131072 (Nat.le_refl _) mem_parameter0
  rw [widthCandidate0_exact] at trace0
  have keep_input0_0 : MemoryAs s0 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame0 (by decide) mem_input0
  have keep_parameter1_0 : MemoryAs s0 "parameter1" 256 (fun i=> fp zero32) :=
    memory_preserve frame0 (by decide) mem_parameter1
  have keep_parameter2_0 : MemoryAs s0 "parameter2" 393216 (fun i=> fp (queryHeads i)) :=
    memory_preserve frame0 (by decide) mem_parameter2
  have keep_parameter3_0 : MemoryAs s0 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame0 (by decide) mem_parameter3
  have keep_parameter4_0 : MemoryAs s0 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame0 (by decide) mem_parameter4
  have keep_parameter5_0 : MemoryAs s0 "parameter5" 524288 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame0 (by decide) mem_parameter5
  have keep_parameter6_0 : MemoryAs s0 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame0 (by decide) mem_parameter6
  exact ⟨s0, trace0, words0, keep_input0_0, keep_parameter1_0, keep_parameter2_0, keep_parameter3_0, keep_parameter4_0, keep_parameter5_0, keep_parameter6_0, fun i => frame0 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_00

attribute [local irreducible] runCandidate1 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_01_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s0 : State Word) (width : Nat) (fits : width ≤ 256)
    (keep_parameter1_0 : MemoryAs s0 "parameter1" 256 (fun i=> fp zero32))
    : ∃ s1, Trace (model (witnessRest rest)) b (widthCandidate1 width).surfaceBody s0 s1 ∧
      MemoryAs s1 "candidate_vmul_1" width (fun i => fp zero32) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmul_1" ∨ width ≤ i → s1.mem r i = s0.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate1 primitive width s0
  exact ⟨pack.val, ⟨pack.property, safeCandidate1 primitive width s0 b (fit "parameter1" 256 (by decide)) fits (fits.trans (fit "candidate_vmul_1" 256 (by decide)))⟩,
    stageWordsCandidate1 primitive width s0 fits keep_parameter1_0, frameCandidate1 primitive width s0⟩

#axiomsClean candidate_projection_step_01_at

private theorem candidate_projection_step_01 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s0 : State Word)
    (words0 : MemoryAs s0 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_input0_0 : MemoryAs s0 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter1_0 : MemoryAs s0 "parameter1" 256 (fun i=> fp zero32))
    (keep_parameter2_0 : MemoryAs s0 "parameter2" 393216 (fun i=> fp (queryHeads i)))
    (keep_parameter3_0 : MemoryAs s0 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_0 : MemoryAs s0 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_0 : MemoryAs s0 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (keep_parameter6_0 : MemoryAs s0 "parameter6" 524288 (fun i=> fp zero32))
    : ∃ s1, Trace (model (witnessRest rest)) b
      candidate1.surfaceBody s0 s1 ∧
      MemoryAs s1 "candidate_vmul_1" 256 (fun i => fp zero32) ∧
      MemoryAs s1 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s1 "parameter2" 393216 (fun i=> fp (queryHeads i)) ∧
      MemoryAs s1 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s1 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s1 "parameter5" 524288 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s1 "parameter6" 524288 (fun i=> fp zero32) ∧
      MemoryAs s1 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      ∀ i, s1.mem "parameter7" i = s0.mem "parameter7" i := by
  obtain ⟨s1, trace1, words1, frame1⟩ :=
    candidate_projection_step_01_at rest b fit s0 256 (Nat.le_refl _) keep_parameter1_0
  rw [widthCandidate1_exact] at trace1
  have keep_input0_1 : MemoryAs s1 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame1 (by decide) keep_input0_0
  have keep_parameter2_1 : MemoryAs s1 "parameter2" 393216 (fun i=> fp (queryHeads i)) :=
    memory_preserve frame1 (by decide) keep_parameter2_0
  have keep_parameter3_1 : MemoryAs s1 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame1 (by decide) keep_parameter3_0
  have keep_parameter4_1 : MemoryAs s1 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame1 (by decide) keep_parameter4_0
  have keep_parameter5_1 : MemoryAs s1 "parameter5" 524288 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame1 (by decide) keep_parameter5_0
  have keep_parameter6_1 : MemoryAs s1 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame1 (by decide) keep_parameter6_0
  have keep_candidate_vmul_1 : MemoryAs s1 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame1 (by decide) words0
  exact ⟨s1, trace1, words1, keep_input0_1, keep_parameter2_1, keep_parameter3_1, keep_parameter4_1, keep_parameter5_1, keep_parameter6_1, keep_candidate_vmul_1, fun i => frame1 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_01

attribute [local irreducible] runCandidate2 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_02_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s1 : State Word) (width : Nat) (fits : width ≤ 256)
    (words1 : MemoryAs s1 "candidate_vmul_1" 256 (fun i => fp zero32))
    : ∃ s2, Trace (model (witnessRest rest)) b (widthCandidate2 width).surfaceBody s1 s2 ∧
      MemoryAs s2 "candidate_vadd" width (fun i => fp one32) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vadd" ∨ width ≤ i → s2.mem r i = s1.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate2 primitive width s1
  exact ⟨pack.val, ⟨pack.property, safeCandidate2 primitive width s1 b (fit "candidate_vmul_1" 256 (by decide)) fits (fits.trans (fit "candidate_vadd" 256 (by decide)))⟩,
    stageWordsCandidate2 primitive width s1 fits words1, frameCandidate2 primitive width s1⟩

#axiomsClean candidate_projection_step_02_at

private theorem candidate_projection_step_02 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s1 : State Word)
    (words1 : MemoryAs s1 "candidate_vmul_1" 256 (fun i => fp zero32))
    (keep_input0_1 : MemoryAs s1 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter2_1 : MemoryAs s1 "parameter2" 393216 (fun i=> fp (queryHeads i)))
    (keep_parameter3_1 : MemoryAs s1 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_1 : MemoryAs s1 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_1 : MemoryAs s1 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (keep_parameter6_1 : MemoryAs s1 "parameter6" 524288 (fun i=> fp zero32))
    (keep_candidate_vmul_1 : MemoryAs s1 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    : ∃ s2, Trace (model (witnessRest rest)) b
      candidate2.surfaceBody s1 s2 ∧
      MemoryAs s2 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s2 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s2 "parameter2" 393216 (fun i=> fp (queryHeads i)) ∧
      MemoryAs s2 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s2 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s2 "parameter5" 524288 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s2 "parameter6" 524288 (fun i=> fp zero32) ∧
      MemoryAs s2 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      ∀ i, s2.mem "parameter7" i = s1.mem "parameter7" i := by
  obtain ⟨s2, trace2, words2, frame2⟩ :=
    candidate_projection_step_02_at rest b fit s1 256 (Nat.le_refl _) words1
  rw [widthCandidate2_exact] at trace2
  have keep_input0_2 : MemoryAs s2 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame2 (by decide) keep_input0_1
  have keep_parameter2_2 : MemoryAs s2 "parameter2" 393216 (fun i=> fp (queryHeads i)) :=
    memory_preserve frame2 (by decide) keep_parameter2_1
  have keep_parameter3_2 : MemoryAs s2 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame2 (by decide) keep_parameter3_1
  have keep_parameter4_2 : MemoryAs s2 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame2 (by decide) keep_parameter4_1
  have keep_parameter5_2 : MemoryAs s2 "parameter5" 524288 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame2 (by decide) keep_parameter5_1
  have keep_parameter6_2 : MemoryAs s2 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame2 (by decide) keep_parameter6_1
  have keep_candidate_vmul_2 : MemoryAs s2 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame2 (by decide) keep_candidate_vmul_1
  exact ⟨s2, trace2, words2, keep_input0_2, keep_parameter2_2, keep_parameter3_2, keep_parameter4_2, keep_parameter5_2, keep_parameter6_2, keep_candidate_vmul_2, fun i => frame2 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_02

attribute [local irreducible] runCandidate3 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_03_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s2 : State Word) (width : Nat) (fits : width ≤ 393216)
    (keep_parameter2_2 : MemoryAs s2 "parameter2" 393216 (fun i=> fp (queryHeads i)))
    : ∃ s3, Trace (model (witnessRest rest)) b (widthCandidate3 width).surfaceBody s2 s3 ∧
      MemoryAs s3 "candidate_vmul_2" width (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmul_2" ∨ width ≤ i → s3.mem r i = s2.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate3 primitive width s2
  exact ⟨pack.val, ⟨pack.property, safeCandidate3 primitive width s2 b (fit "parameter2" 393216 (by decide)) fits (fits.trans (fit "candidate_vmul_2" 393216 (by decide)))⟩,
    stageWordsCandidate3 primitive width s2 fits keep_parameter2_2, frameCandidate3 primitive width s2⟩

#axiomsClean candidate_projection_step_03_at

private theorem candidate_projection_step_03 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s2 : State Word)
    (words2 : MemoryAs s2 "candidate_vadd" 256 (fun i => fp one32))
    (keep_input0_2 : MemoryAs s2 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter2_2 : MemoryAs s2 "parameter2" 393216 (fun i=> fp (queryHeads i)))
    (keep_parameter3_2 : MemoryAs s2 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_2 : MemoryAs s2 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_2 : MemoryAs s2 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (keep_parameter6_2 : MemoryAs s2 "parameter6" 524288 (fun i=> fp zero32))
    (keep_candidate_vmul_2 : MemoryAs s2 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    : ∃ s3, Trace (model (witnessRest rest)) b
      candidate3.surfaceBody s2 s3 ∧
      MemoryAs s3 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s3 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s3 "parameter3" 163840 (fun i=> fp (keyProjection i)) ∧
      MemoryAs s3 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s3 "parameter5" 524288 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s3 "parameter6" 524288 (fun i=> fp zero32) ∧
      MemoryAs s3 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s3 "candidate_vadd" 256 (fun i => fp one32) ∧
      ∀ i, s3.mem "parameter7" i = s2.mem "parameter7" i := by
  obtain ⟨s3, trace3, words3, frame3⟩ :=
    candidate_projection_step_03_at rest b fit s2 393216 (Nat.le_refl _) keep_parameter2_2
  rw [widthCandidate3_exact] at trace3
  have keep_input0_3 : MemoryAs s3 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame3 (by decide) keep_input0_2
  have keep_parameter3_3 : MemoryAs s3 "parameter3" 163840 (fun i=> fp (keyProjection i)) :=
    memory_preserve frame3 (by decide) keep_parameter3_2
  have keep_parameter4_3 : MemoryAs s3 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame3 (by decide) keep_parameter4_2
  have keep_parameter5_3 : MemoryAs s3 "parameter5" 524288 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame3 (by decide) keep_parameter5_2
  have keep_parameter6_3 : MemoryAs s3 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame3 (by decide) keep_parameter6_2
  have keep_candidate_vmul_3 : MemoryAs s3 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame3 (by decide) keep_candidate_vmul_2
  have keep_candidate_vadd_3 : MemoryAs s3 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame3 (by decide) words2
  exact ⟨s3, trace3, words3, keep_input0_3, keep_parameter3_3, keep_parameter4_3, keep_parameter5_3, keep_parameter6_3, keep_candidate_vmul_3, keep_candidate_vadd_3, fun i => frame3 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_03

attribute [local irreducible] runCandidate4 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_04_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s3 : State Word) (width : Nat) (fits : width ≤ 163840)
    (keep_parameter3_3 : MemoryAs s3 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    : ∃ s4, Trace (model (witnessRest rest)) b (widthCandidate4 width).surfaceBody s3 s4 ∧
      MemoryAs s4 "candidate_vmul_3" width (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmul_3" ∨ width ≤ i → s4.mem r i = s3.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate4 primitive width s3
  exact ⟨pack.val, ⟨pack.property, safeCandidate4 primitive width s3 b (fit "parameter3" 163840 (by decide)) fits (fits.trans (fit "candidate_vmul_3" 163840 (by decide)))⟩,
    stageWordsCandidate4 primitive width s3 fits keep_parameter3_3, frameCandidate4 primitive width s3⟩

#axiomsClean candidate_projection_step_04_at

private theorem candidate_projection_step_04 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s3 : State Word)
    (words3 : MemoryAs s3 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_input0_3 : MemoryAs s3 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter3_3 : MemoryAs s3 "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (keep_parameter4_3 : MemoryAs s3 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_3 : MemoryAs s3 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (keep_parameter6_3 : MemoryAs s3 "parameter6" 524288 (fun i=> fp zero32))
    (keep_candidate_vmul_3 : MemoryAs s3 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_3 : MemoryAs s3 "candidate_vadd" 256 (fun i => fp one32))
    : ∃ s4, Trace (model (witnessRest rest)) b
      candidate4.surfaceBody s3 s4 ∧
      MemoryAs s4 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s4 "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs s4 "parameter5" 524288 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s4 "parameter6" 524288 (fun i=> fp zero32) ∧
      MemoryAs s4 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s4 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s4 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      ∀ i, s4.mem "parameter7" i = s3.mem "parameter7" i := by
  obtain ⟨s4, trace4, words4, frame4⟩ :=
    candidate_projection_step_04_at rest b fit s3 163840 (Nat.le_refl _) keep_parameter3_3
  rw [widthCandidate4_exact] at trace4
  have keep_input0_4 : MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame4 (by decide) keep_input0_3
  have keep_parameter4_4 : MemoryAs s4 "parameter4" 256 (fun i=> fp zero32) :=
    memory_preserve frame4 (by decide) keep_parameter4_3
  have keep_parameter5_4 : MemoryAs s4 "parameter5" 524288 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame4 (by decide) keep_parameter5_3
  have keep_parameter6_4 : MemoryAs s4 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame4 (by decide) keep_parameter6_3
  have keep_candidate_vmul_4 : MemoryAs s4 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame4 (by decide) keep_candidate_vmul_3
  have keep_candidate_vadd_4 : MemoryAs s4 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame4 (by decide) keep_candidate_vadd_3
  have keep_candidate_vmul_2_4 : MemoryAs s4 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame4 (by decide) words3
  exact ⟨s4, trace4, words4, keep_input0_4, keep_parameter4_4, keep_parameter5_4, keep_parameter6_4, keep_candidate_vmul_4, keep_candidate_vadd_4, keep_candidate_vmul_2_4, fun i => frame4 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_04

attribute [local irreducible] runCandidate5 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_05_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s4 : State Word) (width : Nat) (fits : width ≤ 256)
    (keep_parameter4_4 : MemoryAs s4 "parameter4" 256 (fun i=> fp zero32))
    : ∃ s5, Trace (model (witnessRest rest)) b (widthCandidate5 width).surfaceBody s4 s5 ∧
      MemoryAs s5 "candidate_vmul_4" width (fun i => fp zero32) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmul_4" ∨ width ≤ i → s5.mem r i = s4.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate5 primitive width s4
  exact ⟨pack.val, ⟨pack.property, safeCandidate5 primitive width s4 b (fit "parameter4" 256 (by decide)) fits (fits.trans (fit "candidate_vmul_4" 256 (by decide)))⟩,
    stageWordsCandidate5 primitive width s4 fits keep_parameter4_4, frameCandidate5 primitive width s4⟩

#axiomsClean candidate_projection_step_05_at

private theorem candidate_projection_step_05 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s4 : State Word)
    (words4 : MemoryAs s4 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_input0_4 : MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter4_4 : MemoryAs s4 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_4 : MemoryAs s4 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (keep_parameter6_4 : MemoryAs s4 "parameter6" 524288 (fun i=> fp zero32))
    (keep_candidate_vmul_4 : MemoryAs s4 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_4 : MemoryAs s4 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_4 : MemoryAs s4 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    : ∃ s5, Trace (model (witnessRest rest)) b
      candidate5.surfaceBody s4 s5 ∧
      MemoryAs s5 "candidate_vmul_4" 256 (fun i => fp zero32) ∧
      MemoryAs s5 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s5 "parameter5" 524288 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s5 "parameter6" 524288 (fun i=> fp zero32) ∧
      MemoryAs s5 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s5 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s5 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s5 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      ∀ i, s5.mem "parameter7" i = s4.mem "parameter7" i := by
  obtain ⟨s5, trace5, words5, frame5⟩ :=
    candidate_projection_step_05_at rest b fit s4 256 (Nat.le_refl _) keep_parameter4_4
  rw [widthCandidate5_exact] at trace5
  have keep_input0_5 : MemoryAs s5 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame5 (by decide) keep_input0_4
  have keep_parameter5_5 : MemoryAs s5 "parameter5" 524288 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame5 (by decide) keep_parameter5_4
  have keep_parameter6_5 : MemoryAs s5 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame5 (by decide) keep_parameter6_4
  have keep_candidate_vmul_5 : MemoryAs s5 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame5 (by decide) keep_candidate_vmul_4
  have keep_candidate_vadd_5 : MemoryAs s5 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame5 (by decide) keep_candidate_vadd_4
  have keep_candidate_vmul_2_5 : MemoryAs s5 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame5 (by decide) keep_candidate_vmul_2_4
  have keep_candidate_vmul_3_5 : MemoryAs s5 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame5 (by decide) words4
  exact ⟨s5, trace5, words5, keep_input0_5, keep_parameter5_5, keep_parameter6_5, keep_candidate_vmul_5, keep_candidate_vadd_5, keep_candidate_vmul_2_5, keep_candidate_vmul_3_5, fun i => frame5 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_05

attribute [local irreducible] runCandidate6 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_06_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s5 : State Word) (width : Nat) (fits : width ≤ 256)
    (words5 : MemoryAs s5 "candidate_vmul_4" 256 (fun i => fp zero32))
    : ∃ s6, Trace (model (witnessRest rest)) b (widthCandidate6 width).surfaceBody s5 s6 ∧
      MemoryAs s6 "candidate_vadd_1" width (fun i => fp one32) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vadd_1" ∨ width ≤ i → s6.mem r i = s5.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate6 primitive width s5
  exact ⟨pack.val, ⟨pack.property, safeCandidate6 primitive width s5 b (fit "candidate_vmul_4" 256 (by decide)) fits (fits.trans (fit "candidate_vadd_1" 256 (by decide)))⟩,
    stageWordsCandidate6 primitive width s5 fits words5, frameCandidate6 primitive width s5⟩

#axiomsClean candidate_projection_step_06_at

private theorem candidate_projection_step_06 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s5 : State Word)
    (words5 : MemoryAs s5 "candidate_vmul_4" 256 (fun i => fp zero32))
    (keep_input0_5 : MemoryAs s5 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter5_5 : MemoryAs s5 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (keep_parameter6_5 : MemoryAs s5 "parameter6" 524288 (fun i=> fp zero32))
    (keep_candidate_vmul_5 : MemoryAs s5 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_5 : MemoryAs s5 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_5 : MemoryAs s5 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_5 : MemoryAs s5 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    : ∃ s6, Trace (model (witnessRest rest)) b
      candidate6.surfaceBody s5 s6 ∧
      MemoryAs s6 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s6 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s6 "parameter5" 524288 (fun i=> fp (keyHeads i)) ∧
      MemoryAs s6 "parameter6" 524288 (fun i=> fp zero32) ∧
      MemoryAs s6 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s6 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s6 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s6 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      ∀ i, s6.mem "parameter7" i = s5.mem "parameter7" i := by
  obtain ⟨s6, trace6, words6, frame6⟩ :=
    candidate_projection_step_06_at rest b fit s5 256 (Nat.le_refl _) words5
  rw [widthCandidate6_exact] at trace6
  have keep_input0_6 : MemoryAs s6 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame6 (by decide) keep_input0_5
  have keep_parameter5_6 : MemoryAs s6 "parameter5" 524288 (fun i=> fp (keyHeads i)) :=
    memory_preserve frame6 (by decide) keep_parameter5_5
  have keep_parameter6_6 : MemoryAs s6 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame6 (by decide) keep_parameter6_5
  have keep_candidate_vmul_6 : MemoryAs s6 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame6 (by decide) keep_candidate_vmul_5
  have keep_candidate_vadd_6 : MemoryAs s6 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame6 (by decide) keep_candidate_vadd_5
  have keep_candidate_vmul_2_6 : MemoryAs s6 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame6 (by decide) keep_candidate_vmul_2_5
  have keep_candidate_vmul_3_6 : MemoryAs s6 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame6 (by decide) keep_candidate_vmul_3_5
  exact ⟨s6, trace6, words6, keep_input0_6, keep_parameter5_6, keep_parameter6_6, keep_candidate_vmul_6, keep_candidate_vadd_6, keep_candidate_vmul_2_6, keep_candidate_vmul_3_6, fun i => frame6 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_06

attribute [local irreducible] runCandidate7 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_07_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s6 : State Word) (width : Nat) (fits : width ≤ 524288)
    (keep_parameter5_6 : MemoryAs s6 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    : ∃ s7, Trace (model (witnessRest rest)) b (widthCandidate7 width).surfaceBody s6 s7 ∧
      MemoryAs s7 "candidate_vmul_5" width (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmul_5" ∨ width ≤ i → s7.mem r i = s6.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate7 primitive width s6
  exact ⟨pack.val, ⟨pack.property, safeCandidate7 primitive width s6 b (fit "parameter5" 524288 (by decide)) fits (fits.trans (fit "candidate_vmul_5" 524288 (by decide)))⟩,
    stageWordsCandidate7 primitive width s6 fits keep_parameter5_6, frameCandidate7 primitive width s6⟩

#axiomsClean candidate_projection_step_07_at

private theorem candidate_projection_step_07 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s6 : State Word)
    (words6 : MemoryAs s6 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_input0_6 : MemoryAs s6 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter5_6 : MemoryAs s6 "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (keep_parameter6_6 : MemoryAs s6 "parameter6" 524288 (fun i=> fp zero32))
    (keep_candidate_vmul_6 : MemoryAs s6 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_6 : MemoryAs s6 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_6 : MemoryAs s6 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_6 : MemoryAs s6 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    : ∃ s7, Trace (model (witnessRest rest)) b
      candidate7.surfaceBody s6 s7 ∧
      MemoryAs s7 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s7 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s7 "parameter6" 524288 (fun i=> fp zero32) ∧
      MemoryAs s7 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s7 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s7 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s7 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s7 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      ∀ i, s7.mem "parameter7" i = s6.mem "parameter7" i := by
  obtain ⟨s7, trace7, words7, frame7⟩ :=
    candidate_projection_step_07_at rest b fit s6 524288 (Nat.le_refl _) keep_parameter5_6
  rw [widthCandidate7_exact] at trace7
  have keep_input0_7 : MemoryAs s7 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame7 (by decide) keep_input0_6
  have keep_parameter6_7 : MemoryAs s7 "parameter6" 524288 (fun i=> fp zero32) :=
    memory_preserve frame7 (by decide) keep_parameter6_6
  have keep_candidate_vmul_7 : MemoryAs s7 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame7 (by decide) keep_candidate_vmul_6
  have keep_candidate_vadd_7 : MemoryAs s7 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame7 (by decide) keep_candidate_vadd_6
  have keep_candidate_vmul_2_7 : MemoryAs s7 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame7 (by decide) keep_candidate_vmul_2_6
  have keep_candidate_vmul_3_7 : MemoryAs s7 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame7 (by decide) keep_candidate_vmul_3_6
  have keep_candidate_vadd_1_7 : MemoryAs s7 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame7 (by decide) words6
  exact ⟨s7, trace7, words7, keep_input0_7, keep_parameter6_7, keep_candidate_vmul_7, keep_candidate_vadd_7, keep_candidate_vmul_2_7, keep_candidate_vmul_3_7, keep_candidate_vadd_1_7, fun i => frame7 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_07

attribute [local irreducible] runCandidate8 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_08_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s7 : State Word) (width : Nat) (fits : width ≤ 524288)
    (keep_parameter6_7 : MemoryAs s7 "parameter6" 524288 (fun i=> fp zero32))
    : ∃ s8, Trace (model (witnessRest rest)) b (widthCandidate8 width).surfaceBody s7 s8 ∧
      MemoryAs s8 "candidate_vmul_6" width (fun i => fp zero32) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmul_6" ∨ width ≤ i → s8.mem r i = s7.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate8 primitive width s7
  exact ⟨pack.val, ⟨pack.property, safeCandidate8 primitive width s7 b (fit "parameter6" 524288 (by decide)) fits (fits.trans (fit "candidate_vmul_6" 524288 (by decide)))⟩,
    stageWordsCandidate8 primitive width s7 fits keep_parameter6_7, frameCandidate8 primitive width s7⟩

#axiomsClean candidate_projection_step_08_at

private theorem candidate_projection_step_08 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s7 : State Word)
    (words7 : MemoryAs s7 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_input0_7 : MemoryAs s7 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter6_7 : MemoryAs s7 "parameter6" 524288 (fun i=> fp zero32))
    (keep_candidate_vmul_7 : MemoryAs s7 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_7 : MemoryAs s7 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_7 : MemoryAs s7 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_7 : MemoryAs s7 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_candidate_vadd_1_7 : MemoryAs s7 "candidate_vadd_1" 256 (fun i => fp one32))
    : ∃ s8, Trace (model (witnessRest rest)) b
      candidate8.surfaceBody s7 s8 ∧
      MemoryAs s8 "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s8 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs s8 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s8 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s8 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s8 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s8 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      ∀ i, s8.mem "parameter7" i = s7.mem "parameter7" i := by
  obtain ⟨s8, trace8, words8, frame8⟩ :=
    candidate_projection_step_08_at rest b fit s7 524288 (Nat.le_refl _) keep_parameter6_7
  rw [widthCandidate8_exact] at trace8
  have keep_input0_8 : MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame8 (by decide) keep_input0_7
  have keep_candidate_vmul_8 : MemoryAs s8 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) :=
    memory_preserve frame8 (by decide) keep_candidate_vmul_7
  have keep_candidate_vadd_8 : MemoryAs s8 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame8 (by decide) keep_candidate_vadd_7
  have keep_candidate_vmul_2_8 : MemoryAs s8 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame8 (by decide) keep_candidate_vmul_2_7
  have keep_candidate_vmul_3_8 : MemoryAs s8 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame8 (by decide) keep_candidate_vmul_3_7
  have keep_candidate_vadd_1_8 : MemoryAs s8 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame8 (by decide) keep_candidate_vadd_1_7
  have keep_candidate_vmul_5_8 : MemoryAs s8 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame8 (by decide) words7
  exact ⟨s8, trace8, words8, keep_input0_8, keep_candidate_vmul_8, keep_candidate_vadd_8, keep_candidate_vmul_2_8, keep_candidate_vmul_3_8, keep_candidate_vadd_1_8, keep_candidate_vmul_5_8, fun i => frame8 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_08

attribute [local irreducible] runCandidate9 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_09_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s8 : State Word) (width : Nat) (fits : width ≤ 131072)
    (keep_candidate_vmul_8 : MemoryAs s8 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    : ∃ s9, Trace (model (witnessRest rest)) b (widthCandidate9 width).surfaceBody s8 s9 ∧
      MemoryAs s9 "candidate_vto_copy" width (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy" ∨ width ≤ i → s9.mem r i = s8.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate9 primitive width s8
  exact ⟨pack.val, ⟨pack.property, safeCandidate9 primitive width s8 b (fit "candidate_vmul" 131072 (by decide)) fits (fits.trans (fit "candidate_vto_copy" 131072 (by decide)))⟩,
    stageWordsCandidate9 primitive width s8 fits keep_candidate_vmul_8, frameCandidate9 primitive width s8⟩

#axiomsClean candidate_projection_step_09_at

private theorem candidate_projection_step_09 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s8 : State Word)
    (words8 : MemoryAs s8 "candidate_vmul_6" 524288 (fun i => fp zero32))
    (keep_input0_8 : MemoryAs s8 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vmul_8 : MemoryAs s8 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_8 : MemoryAs s8 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_8 : MemoryAs s8 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_8 : MemoryAs s8 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_candidate_vadd_1_8 : MemoryAs s8 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_candidate_vmul_5_8 : MemoryAs s8 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    : ∃ s9, Trace (model (witnessRest rest)) b
      candidate9.surfaceBody s8 s9 ∧
      MemoryAs s9 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s9 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s9 "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs s9 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s9 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s9 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s9 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s9 "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      ∀ i, s9.mem "parameter7" i = s8.mem "parameter7" i := by
  obtain ⟨s9, trace9, words9, frame9⟩ :=
    candidate_projection_step_09_at rest b fit s8 131072 (Nat.le_refl _) keep_candidate_vmul_8
  rw [widthCandidate9_exact] at trace9
  have keep_input0_9 : MemoryAs s9 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame9 (by decide) keep_input0_8
  have keep_candidate_vadd_9 : MemoryAs s9 "candidate_vadd" 256 (fun i => fp one32) :=
    memory_preserve frame9 (by decide) keep_candidate_vadd_8
  have keep_candidate_vmul_2_9 : MemoryAs s9 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame9 (by decide) keep_candidate_vmul_2_8
  have keep_candidate_vmul_3_9 : MemoryAs s9 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame9 (by decide) keep_candidate_vmul_3_8
  have keep_candidate_vadd_1_9 : MemoryAs s9 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame9 (by decide) keep_candidate_vadd_1_8
  have keep_candidate_vmul_5_9 : MemoryAs s9 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame9 (by decide) keep_candidate_vmul_5_8
  have keep_candidate_vmul_6_9 : MemoryAs s9 "candidate_vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame9 (by decide) words8
  exact ⟨s9, trace9, words9, keep_input0_9, keep_candidate_vadd_9, keep_candidate_vmul_2_9, keep_candidate_vmul_3_9, keep_candidate_vadd_1_9, keep_candidate_vmul_5_9, keep_candidate_vmul_6_9, fun i => frame9 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_09

theorem candidate_projection_chunk0 (rest : Algebra Word) (b : RegionName→Nat) (fit : ProjectionFits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 393216 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 524288 (fun i=> fp zero32)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate0.surfaceBody ++
      candidate1.surfaceBody ++
      candidate2.surfaceBody ++
      candidate3.surfaceBody ++
      candidate4.surfaceBody ++
      candidate5.surfaceBody ++
      candidate6.surfaceBody ++
      candidate7.surfaceBody ++
      candidate8.surfaceBody ++
      candidate9.surfaceBody) s t ∧
      MemoryAs t "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      ∀ i, t.mem "parameter7" i = s.mem "parameter7" i := by
  obtain ⟨s0, trace0, words0, keep_input0_0, keep_parameter1_0, keep_parameter2_0, keep_parameter3_0, keep_parameter4_0, keep_parameter5_0, keep_parameter6_0, preserve0⟩ :=
    candidate_projection_step_00 rest b fit s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2 mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6
  obtain ⟨s1, trace1, words1, keep_input0_1, keep_parameter2_1, keep_parameter3_1, keep_parameter4_1, keep_parameter5_1, keep_parameter6_1, keep_candidate_vmul_1, preserve1⟩ :=
    candidate_projection_step_01 rest b fit s0 words0 keep_input0_0 keep_parameter1_0 keep_parameter2_0 keep_parameter3_0 keep_parameter4_0 keep_parameter5_0 keep_parameter6_0
  obtain ⟨s2, trace2, words2, keep_input0_2, keep_parameter2_2, keep_parameter3_2, keep_parameter4_2, keep_parameter5_2, keep_parameter6_2, keep_candidate_vmul_2, preserve2⟩ :=
    candidate_projection_step_02 rest b fit s1 words1 keep_input0_1 keep_parameter2_1 keep_parameter3_1 keep_parameter4_1 keep_parameter5_1 keep_parameter6_1 keep_candidate_vmul_1
  obtain ⟨s3, trace3, words3, keep_input0_3, keep_parameter3_3, keep_parameter4_3, keep_parameter5_3, keep_parameter6_3, keep_candidate_vmul_3, keep_candidate_vadd_3, preserve3⟩ :=
    candidate_projection_step_03 rest b fit s2 words2 keep_input0_2 keep_parameter2_2 keep_parameter3_2 keep_parameter4_2 keep_parameter5_2 keep_parameter6_2 keep_candidate_vmul_2
  obtain ⟨s4, trace4, words4, keep_input0_4, keep_parameter4_4, keep_parameter5_4, keep_parameter6_4, keep_candidate_vmul_4, keep_candidate_vadd_4, keep_candidate_vmul_2_4, preserve4⟩ :=
    candidate_projection_step_04 rest b fit s3 words3 keep_input0_3 keep_parameter3_3 keep_parameter4_3 keep_parameter5_3 keep_parameter6_3 keep_candidate_vmul_3 keep_candidate_vadd_3
  obtain ⟨s5, trace5, words5, keep_input0_5, keep_parameter5_5, keep_parameter6_5, keep_candidate_vmul_5, keep_candidate_vadd_5, keep_candidate_vmul_2_5, keep_candidate_vmul_3_5, preserve5⟩ :=
    candidate_projection_step_05 rest b fit s4 words4 keep_input0_4 keep_parameter4_4 keep_parameter5_4 keep_parameter6_4 keep_candidate_vmul_4 keep_candidate_vadd_4 keep_candidate_vmul_2_4
  obtain ⟨s6, trace6, words6, keep_input0_6, keep_parameter5_6, keep_parameter6_6, keep_candidate_vmul_6, keep_candidate_vadd_6, keep_candidate_vmul_2_6, keep_candidate_vmul_3_6, preserve6⟩ :=
    candidate_projection_step_06 rest b fit s5 words5 keep_input0_5 keep_parameter5_5 keep_parameter6_5 keep_candidate_vmul_5 keep_candidate_vadd_5 keep_candidate_vmul_2_5 keep_candidate_vmul_3_5
  obtain ⟨s7, trace7, words7, keep_input0_7, keep_parameter6_7, keep_candidate_vmul_7, keep_candidate_vadd_7, keep_candidate_vmul_2_7, keep_candidate_vmul_3_7, keep_candidate_vadd_1_7, preserve7⟩ :=
    candidate_projection_step_07 rest b fit s6 words6 keep_input0_6 keep_parameter5_6 keep_parameter6_6 keep_candidate_vmul_6 keep_candidate_vadd_6 keep_candidate_vmul_2_6 keep_candidate_vmul_3_6
  obtain ⟨s8, trace8, words8, keep_input0_8, keep_candidate_vmul_8, keep_candidate_vadd_8, keep_candidate_vmul_2_8, keep_candidate_vmul_3_8, keep_candidate_vadd_1_8, keep_candidate_vmul_5_8, preserve8⟩ :=
    candidate_projection_step_08 rest b fit s7 words7 keep_input0_7 keep_parameter6_7 keep_candidate_vmul_7 keep_candidate_vadd_7 keep_candidate_vmul_2_7 keep_candidate_vmul_3_7 keep_candidate_vadd_1_7
  obtain ⟨s9, trace9, words9, keep_input0_9, keep_candidate_vadd_9, keep_candidate_vmul_2_9, keep_candidate_vmul_3_9, keep_candidate_vadd_1_9, keep_candidate_vmul_5_9, keep_candidate_vmul_6_9, preserve9⟩ :=
    candidate_projection_step_09 rest b fit s8 words8 keep_input0_8 keep_candidate_vmul_8 keep_candidate_vadd_8 keep_candidate_vmul_2_8 keep_candidate_vmul_3_8 keep_candidate_vadd_1_8 keep_candidate_vmul_5_8
  refine ⟨s9,trace0.concat (trace1.concat (trace2.concat (trace3.concat (trace4.concat (trace5.concat (trace6.concat (trace7.concat (trace8.concat (trace9))))))))),keep_candidate_vadd_9,keep_candidate_vadd_1_9,keep_candidate_vmul_2_9,keep_candidate_vmul_3_9,keep_candidate_vmul_5_9,keep_candidate_vmul_6_9,words9,keep_input0_9, ?_⟩
  intro i
  exact (preserve9 i).trans ((preserve8 i).trans ((preserve7 i).trans ((preserve6 i).trans ((preserve5 i).trans ((preserve4 i).trans ((preserve3 i).trans ((preserve2 i).trans ((preserve1 i).trans (preserve0 i)))))))))

#axiomsClean candidate_projection_chunk0

theorem candidate_chunk0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 393216 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 524288 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 524288 (fun i=> fp zero32)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate0.surfaceBody ++
      candidate1.surfaceBody ++
      candidate2.surfaceBody ++
      candidate3.surfaceBody ++
      candidate4.surfaceBody ++
      candidate5.surfaceBody ++
      candidate6.surfaceBody ++
      candidate7.surfaceBody ++
      candidate8.surfaceBody ++
      candidate9.surfaceBody) s t ∧
      MemoryAs t "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  obtain ⟨t, ran, mem_candidate_vadd, mem_candidate_vadd_1, mem_candidate_vmul_2, mem_candidate_vmul_3, mem_candidate_vmul_5, mem_candidate_vmul_6, mem_candidate_vto_copy, mem_input0, _⟩ :=
    candidate_projection_chunk0 rest b (projection_fits fit) s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2 mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6
  exact ⟨t, ran, mem_candidate_vadd, mem_candidate_vadd_1, mem_candidate_vmul_2, mem_candidate_vmul_3, mem_candidate_vmul_5, mem_candidate_vmul_6, mem_candidate_vto_copy, mem_input0⟩

#axiomsClean candidate_chunk0

end
end VeriTile.Triton.FP.NonAbsorbWideScore
