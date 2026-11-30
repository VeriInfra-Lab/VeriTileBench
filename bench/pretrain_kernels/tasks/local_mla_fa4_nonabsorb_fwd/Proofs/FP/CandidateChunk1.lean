import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionCapacity
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate10Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate11Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate12Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate13Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate14Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate15Words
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

attribute [local irreducible] runCandidate10 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_10_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s : State Word) (width : Nat) (fits : width ≤ 256)
    (mem_candidate_vadd : MemoryAs s "candidate_vadd" 256 (fun i => fp one32))
    : ∃ s10, Trace (model (witnessRest rest)) b (widthCandidate10 width).surfaceBody s s10 ∧
      MemoryAs s10 "candidate_vto_copy_1" width (fun i => bf one16) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_1" ∨ width ≤ i → s10.mem r i = s.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate10 primitive width s
  exact ⟨pack.val, ⟨pack.property, safeCandidate10 primitive width s b (fit "candidate_vadd" 256 (by decide)) fits (fits.trans (fit "candidate_vto_copy_1" 256 (by decide)))⟩,
    stageWordsCandidate10 primitive width s fits mem_candidate_vadd, frameCandidate10 primitive width s⟩

#axiomsClean candidate_projection_step_10_at

private theorem candidate_projection_step_10 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s : State Word)
    (mem_candidate_vadd : MemoryAs s "candidate_vadd" 256 (fun i => fp one32))
    (mem_candidate_vadd_1 : MemoryAs s "candidate_vadd_1" 256 (fun i => fp one32))
    (mem_candidate_vmul_2 : MemoryAs s "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_candidate_vmul_3 : MemoryAs s "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_candidate_vmul_5 : MemoryAs s "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_candidate_vmul_6 : MemoryAs s "candidate_vmul_6" 524288 (fun i => fp zero32))
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    : ∃ s10, Trace (model (witnessRest rest)) b
      candidate10.surfaceBody s s10 ∧
      MemoryAs s10 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s10 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s10 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s10 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s10 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s10 "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s10 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)) ∧
      ∀ i, s10.mem "parameter7" i = s.mem "parameter7" i := by
  obtain ⟨s10, trace10, words10, frame10⟩ :=
    candidate_projection_step_10_at rest b fit s 256 (Nat.le_refl _) mem_candidate_vadd
  rw [widthCandidate10_exact] at trace10
  have keep_candidate_vadd_1_10 : MemoryAs s10 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame10 (by decide) mem_candidate_vadd_1
  have keep_candidate_vmul_2_10 : MemoryAs s10 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_2
  have keep_candidate_vmul_3_10 : MemoryAs s10 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_3
  have keep_candidate_vmul_5_10 : MemoryAs s10 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_5
  have keep_candidate_vmul_6_10 : MemoryAs s10 "candidate_vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_6
  have keep_candidate_vto_copy_10 : MemoryAs s10 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame10 (by decide) mem_candidate_vto_copy
  have keep_input0_10 : MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame10 (by decide) mem_input0
  exact ⟨s10, trace10, words10, keep_candidate_vadd_1_10, keep_candidate_vmul_2_10, keep_candidate_vmul_3_10, keep_candidate_vmul_5_10, keep_candidate_vmul_6_10, keep_candidate_vto_copy_10, keep_input0_10, fun i => frame10 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_10

attribute [local irreducible] runCandidate11 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_11_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s10 : State Word) (width : Nat) (fits : width ≤ 393216)
    (keep_candidate_vmul_2_10 : MemoryAs s10 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    : ∃ s11, Trace (model (witnessRest rest)) b (widthCandidate11 width).surfaceBody s10 s11 ∧
      MemoryAs s11 "candidate_vto_copy_2" width (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_2" ∨ width ≤ i → s11.mem r i = s10.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate11 primitive width s10
  exact ⟨pack.val, ⟨pack.property, safeCandidate11 primitive width s10 b (fit "candidate_vmul_2" 393216 (by decide)) fits (fits.trans (fit "candidate_vto_copy_2" 393216 (by decide)))⟩,
    stageWordsCandidate11 primitive width s10 fits keep_candidate_vmul_2_10, frameCandidate11 primitive width s10⟩

#axiomsClean candidate_projection_step_11_at

private theorem candidate_projection_step_11 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s10 : State Word)
    (words10 : MemoryAs s10 "candidate_vto_copy_1" 256 (fun i => bf one16))
    (keep_candidate_vadd_1_10 : MemoryAs s10 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_10 : MemoryAs s10 "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_10 : MemoryAs s10 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_candidate_vmul_5_10 : MemoryAs s10 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_candidate_vmul_6_10 : MemoryAs s10 "candidate_vmul_6" 524288 (fun i => fp zero32))
    (keep_candidate_vto_copy_10 : MemoryAs s10 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_10 : MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)))
    : ∃ s11, Trace (model (witnessRest rest)) b
      candidate11.surfaceBody s10 s11 ∧
      MemoryAs s11 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s11 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s11 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s11 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s11 "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s11 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s11 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      ∀ i, s11.mem "parameter7" i = s10.mem "parameter7" i := by
  obtain ⟨s11, trace11, words11, frame11⟩ :=
    candidate_projection_step_11_at rest b fit s10 393216 (Nat.le_refl _) keep_candidate_vmul_2_10
  rw [widthCandidate11_exact] at trace11
  have keep_candidate_vadd_1_11 : MemoryAs s11 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame11 (by decide) keep_candidate_vadd_1_10
  have keep_candidate_vmul_3_11 : MemoryAs s11 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame11 (by decide) keep_candidate_vmul_3_10
  have keep_candidate_vmul_5_11 : MemoryAs s11 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame11 (by decide) keep_candidate_vmul_5_10
  have keep_candidate_vmul_6_11 : MemoryAs s11 "candidate_vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame11 (by decide) keep_candidate_vmul_6_10
  have keep_candidate_vto_copy_11 : MemoryAs s11 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame11 (by decide) keep_candidate_vto_copy_10
  have keep_input0_11 : MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame11 (by decide) keep_input0_10
  have keep_candidate_vto_copy_1_11 : MemoryAs s11 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame11 (by decide) words10
  exact ⟨s11, trace11, words11, keep_candidate_vadd_1_11, keep_candidate_vmul_3_11, keep_candidate_vmul_5_11, keep_candidate_vmul_6_11, keep_candidate_vto_copy_11, keep_input0_11, keep_candidate_vto_copy_1_11, fun i => frame11 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_11

attribute [local irreducible] runCandidate12 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_12_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s11 : State Word) (width : Nat) (fits : width ≤ 163840)
    (keep_candidate_vmul_3_11 : MemoryAs s11 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    : ∃ s12, Trace (model (witnessRest rest)) b (widthCandidate12 width).surfaceBody s11 s12 ∧
      MemoryAs s12 "candidate_vto_copy_3" width (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_3" ∨ width ≤ i → s12.mem r i = s11.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate12 primitive width s11
  exact ⟨pack.val, ⟨pack.property, safeCandidate12 primitive width s11 b (fit "candidate_vmul_3" 163840 (by decide)) fits (fits.trans (fit "candidate_vto_copy_3" 163840 (by decide)))⟩,
    stageWordsCandidate12 primitive width s11 fits keep_candidate_vmul_3_11, frameCandidate12 primitive width s11⟩

#axiomsClean candidate_projection_step_12_at

private theorem candidate_projection_step_12 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s11 : State Word)
    (words11 : MemoryAs s11 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_candidate_vadd_1_11 : MemoryAs s11 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_candidate_vmul_3_11 : MemoryAs s11 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_candidate_vmul_5_11 : MemoryAs s11 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_candidate_vmul_6_11 : MemoryAs s11 "candidate_vmul_6" 524288 (fun i => fp zero32))
    (keep_candidate_vto_copy_11 : MemoryAs s11 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_11 : MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vto_copy_1_11 : MemoryAs s11 "candidate_vto_copy_1" 256 (fun i => bf one16))
    : ∃ s12, Trace (model (witnessRest rest)) b
      candidate12.surfaceBody s11 s12 ∧
      MemoryAs s12 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s12 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s12 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s12 "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s12 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s12 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s12 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      ∀ i, s12.mem "parameter7" i = s11.mem "parameter7" i := by
  obtain ⟨s12, trace12, words12, frame12⟩ :=
    candidate_projection_step_12_at rest b fit s11 163840 (Nat.le_refl _) keep_candidate_vmul_3_11
  rw [widthCandidate12_exact] at trace12
  have keep_candidate_vadd_1_12 : MemoryAs s12 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame12 (by decide) keep_candidate_vadd_1_11
  have keep_candidate_vmul_5_12 : MemoryAs s12 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame12 (by decide) keep_candidate_vmul_5_11
  have keep_candidate_vmul_6_12 : MemoryAs s12 "candidate_vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame12 (by decide) keep_candidate_vmul_6_11
  have keep_candidate_vto_copy_12 : MemoryAs s12 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame12 (by decide) keep_candidate_vto_copy_11
  have keep_input0_12 : MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame12 (by decide) keep_input0_11
  have keep_candidate_vto_copy_1_12 : MemoryAs s12 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame12 (by decide) keep_candidate_vto_copy_1_11
  have keep_candidate_vto_copy_2_12 : MemoryAs s12 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame12 (by decide) words11
  exact ⟨s12, trace12, words12, keep_candidate_vadd_1_12, keep_candidate_vmul_5_12, keep_candidate_vmul_6_12, keep_candidate_vto_copy_12, keep_input0_12, keep_candidate_vto_copy_1_12, keep_candidate_vto_copy_2_12, fun i => frame12 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_12

attribute [local irreducible] runCandidate13 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_13_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s12 : State Word) (width : Nat) (fits : width ≤ 256)
    (keep_candidate_vadd_1_12 : MemoryAs s12 "candidate_vadd_1" 256 (fun i => fp one32))
    : ∃ s13, Trace (model (witnessRest rest)) b (widthCandidate13 width).surfaceBody s12 s13 ∧
      MemoryAs s13 "candidate_vto_copy_4" width (fun i => bf one16) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_4" ∨ width ≤ i → s13.mem r i = s12.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate13 primitive width s12
  exact ⟨pack.val, ⟨pack.property, safeCandidate13 primitive width s12 b (fit "candidate_vadd_1" 256 (by decide)) fits (fits.trans (fit "candidate_vto_copy_4" 256 (by decide)))⟩,
    stageWordsCandidate13 primitive width s12 fits keep_candidate_vadd_1_12, frameCandidate13 primitive width s12⟩

#axiomsClean candidate_projection_step_13_at

private theorem candidate_projection_step_13 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s12 : State Word)
    (words12 : MemoryAs s12 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_candidate_vadd_1_12 : MemoryAs s12 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_candidate_vmul_5_12 : MemoryAs s12 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_candidate_vmul_6_12 : MemoryAs s12 "candidate_vmul_6" 524288 (fun i => fp zero32))
    (keep_candidate_vto_copy_12 : MemoryAs s12 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_12 : MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vto_copy_1_12 : MemoryAs s12 "candidate_vto_copy_1" 256 (fun i => bf one16))
    (keep_candidate_vto_copy_2_12 : MemoryAs s12 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    : ∃ s13, Trace (model (witnessRest rest)) b
      candidate13.surfaceBody s12 s13 ∧
      MemoryAs s13 "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s13 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s13 "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s13 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s13 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s13 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s13 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      ∀ i, s13.mem "parameter7" i = s12.mem "parameter7" i := by
  obtain ⟨s13, trace13, words13, frame13⟩ :=
    candidate_projection_step_13_at rest b fit s12 256 (Nat.le_refl _) keep_candidate_vadd_1_12
  rw [widthCandidate13_exact] at trace13
  have keep_candidate_vmul_5_13 : MemoryAs s13 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame13 (by decide) keep_candidate_vmul_5_12
  have keep_candidate_vmul_6_13 : MemoryAs s13 "candidate_vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame13 (by decide) keep_candidate_vmul_6_12
  have keep_candidate_vto_copy_13 : MemoryAs s13 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame13 (by decide) keep_candidate_vto_copy_12
  have keep_input0_13 : MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame13 (by decide) keep_input0_12
  have keep_candidate_vto_copy_1_13 : MemoryAs s13 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame13 (by decide) keep_candidate_vto_copy_1_12
  have keep_candidate_vto_copy_2_13 : MemoryAs s13 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame13 (by decide) keep_candidate_vto_copy_2_12
  have keep_candidate_vto_copy_3_13 : MemoryAs s13 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame13 (by decide) words12
  exact ⟨s13, trace13, words13, keep_candidate_vmul_5_13, keep_candidate_vmul_6_13, keep_candidate_vto_copy_13, keep_input0_13, keep_candidate_vto_copy_1_13, keep_candidate_vto_copy_2_13, keep_candidate_vto_copy_3_13, fun i => frame13 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_13

attribute [local irreducible] runCandidate14 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_14_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s13 : State Word) (width : Nat) (fits : width ≤ 524288)
    (keep_candidate_vmul_5_13 : MemoryAs s13 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    : ∃ s14, Trace (model (witnessRest rest)) b (widthCandidate14 width).surfaceBody s13 s14 ∧
      MemoryAs s14 "candidate_vto_copy_5" width (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_5" ∨ width ≤ i → s14.mem r i = s13.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate14 primitive width s13
  exact ⟨pack.val, ⟨pack.property, safeCandidate14 primitive width s13 b (fit "candidate_vmul_5" 524288 (by decide)) fits (fits.trans (fit "candidate_vto_copy_5" 524288 (by decide)))⟩,
    stageWordsCandidate14 primitive width s13 fits keep_candidate_vmul_5_13, frameCandidate14 primitive width s13⟩

#axiomsClean candidate_projection_step_14_at

private theorem candidate_projection_step_14 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s13 : State Word)
    (words13 : MemoryAs s13 "candidate_vto_copy_4" 256 (fun i => bf one16))
    (keep_candidate_vmul_5_13 : MemoryAs s13 "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_candidate_vmul_6_13 : MemoryAs s13 "candidate_vmul_6" 524288 (fun i => fp zero32))
    (keep_candidate_vto_copy_13 : MemoryAs s13 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_13 : MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vto_copy_1_13 : MemoryAs s13 "candidate_vto_copy_1" 256 (fun i => bf one16))
    (keep_candidate_vto_copy_2_13 : MemoryAs s13 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_candidate_vto_copy_3_13 : MemoryAs s13 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    : ∃ s14, Trace (model (witnessRest rest)) b
      candidate14.surfaceBody s13 s14 ∧
      MemoryAs s14 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs s14 "candidate_vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s14 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s14 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s14 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s14 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s14 "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      ∀ i, s14.mem "parameter7" i = s13.mem "parameter7" i := by
  obtain ⟨s14, trace14, words14, frame14⟩ :=
    candidate_projection_step_14_at rest b fit s13 524288 (Nat.le_refl _) keep_candidate_vmul_5_13
  rw [widthCandidate14_exact] at trace14
  have keep_candidate_vmul_6_14 : MemoryAs s14 "candidate_vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame14 (by decide) keep_candidate_vmul_6_13
  have keep_candidate_vto_copy_14 : MemoryAs s14 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_13
  have keep_input0_14 : MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame14 (by decide) keep_input0_13
  have keep_candidate_vto_copy_1_14 : MemoryAs s14 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_1_13
  have keep_candidate_vto_copy_2_14 : MemoryAs s14 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_2_13
  have keep_candidate_vto_copy_3_14 : MemoryAs s14 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_3_13
  have keep_candidate_vto_copy_4_14 : MemoryAs s14 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame14 (by decide) words13
  exact ⟨s14, trace14, words14, keep_candidate_vmul_6_14, keep_candidate_vto_copy_14, keep_input0_14, keep_candidate_vto_copy_1_14, keep_candidate_vto_copy_2_14, keep_candidate_vto_copy_3_14, keep_candidate_vto_copy_4_14, fun i => frame14 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_14

attribute [local irreducible] runCandidate15 model ComputeKernel.surfaceBody in
private theorem candidate_projection_step_15_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s14 : State Word) (width : Nat) (fits : width ≤ 524288)
    (keep_candidate_vmul_6_14 : MemoryAs s14 "candidate_vmul_6" 524288 (fun i => fp zero32))
    : ∃ s15, Trace (model (witnessRest rest)) b (widthCandidate15 width).surfaceBody s14 s15 ∧
      MemoryAs s15 "candidate_vto_copy_6" width (fun i => bf plus16) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_6" ∨ width ≤ i → s15.mem r i = s14.mem r i) := by
  let primitive := witnessRest rest
  let pack := runCandidate15 primitive width s14
  exact ⟨pack.val, ⟨pack.property, safeCandidate15 primitive width s14 b (fit "candidate_vmul_6" 524288 (by decide)) fits (fits.trans (fit "candidate_vto_copy_6" 524288 (by decide)))⟩,
    stageWordsCandidate15 primitive width s14 fits keep_candidate_vmul_6_14, frameCandidate15 primitive width s14⟩

#axiomsClean candidate_projection_step_15_at

private theorem candidate_projection_step_15 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s14 : State Word)
    (words14 : MemoryAs s14 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vmul_6_14 : MemoryAs s14 "candidate_vmul_6" 524288 (fun i => fp zero32))
    (keep_candidate_vto_copy_14 : MemoryAs s14 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_14 : MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vto_copy_1_14 : MemoryAs s14 "candidate_vto_copy_1" 256 (fun i => bf one16))
    (keep_candidate_vto_copy_2_14 : MemoryAs s14 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_candidate_vto_copy_3_14 : MemoryAs s14 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_candidate_vto_copy_4_14 : MemoryAs s14 "candidate_vto_copy_4" 256 (fun i => bf one16))
    : ∃ s15, Trace (model (witnessRest rest)) b
      candidate15.surfaceBody s14 s15 ∧
      MemoryAs s15 "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs s15 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s15 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s15 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s15 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s15 "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s15 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      ∀ i, s15.mem "parameter7" i = s14.mem "parameter7" i := by
  obtain ⟨s15, trace15, words15, frame15⟩ :=
    candidate_projection_step_15_at rest b fit s14 524288 (Nat.le_refl _) keep_candidate_vmul_6_14
  rw [widthCandidate15_exact] at trace15
  have keep_candidate_vto_copy_15 : MemoryAs s15 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_14
  have keep_input0_15 : MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame15 (by decide) keep_input0_14
  have keep_candidate_vto_copy_1_15 : MemoryAs s15 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_1_14
  have keep_candidate_vto_copy_2_15 : MemoryAs s15 "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_2_14
  have keep_candidate_vto_copy_3_15 : MemoryAs s15 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_3_14
  have keep_candidate_vto_copy_4_15 : MemoryAs s15 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_4_14
  have keep_candidate_vto_copy_5_15 : MemoryAs s15 "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame15 (by decide) words14
  exact ⟨s15, trace15, words15, keep_candidate_vto_copy_15, keep_input0_15, keep_candidate_vto_copy_1_15, keep_candidate_vto_copy_2_15, keep_candidate_vto_copy_3_15, keep_candidate_vto_copy_4_15, keep_candidate_vto_copy_5_15, fun i => frame15 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean candidate_projection_step_15

theorem candidate_projection_chunk1 (rest : Algebra Word) (b : RegionName→Nat) (fit : ProjectionFits b) (s : State Word)
    (mem_candidate_vadd : MemoryAs s "candidate_vadd" 256 (fun i => fp one32))
    (mem_candidate_vadd_1 : MemoryAs s "candidate_vadd_1" 256 (fun i => fp one32))
    (mem_candidate_vmul_2 : MemoryAs s "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_candidate_vmul_3 : MemoryAs s "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_candidate_vmul_5 : MemoryAs s "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_candidate_vmul_6 : MemoryAs s "candidate_vmul_6" 524288 (fun i => fp zero32))
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate10.surfaceBody ++
      candidate11.surfaceBody ++
      candidate12.surfaceBody ++
      candidate13.surfaceBody ++
      candidate14.surfaceBody ++
      candidate15.surfaceBody) s t ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      ∀ i, t.mem "parameter7" i = s.mem "parameter7" i := by
  obtain ⟨s10, trace10, words10, keep_candidate_vadd_1_10, keep_candidate_vmul_2_10, keep_candidate_vmul_3_10, keep_candidate_vmul_5_10, keep_candidate_vmul_6_10, keep_candidate_vto_copy_10, keep_input0_10, preserve10⟩ :=
    candidate_projection_step_10 rest b fit s mem_candidate_vadd mem_candidate_vadd_1 mem_candidate_vmul_2 mem_candidate_vmul_3 mem_candidate_vmul_5 mem_candidate_vmul_6 mem_candidate_vto_copy mem_input0
  obtain ⟨s11, trace11, words11, keep_candidate_vadd_1_11, keep_candidate_vmul_3_11, keep_candidate_vmul_5_11, keep_candidate_vmul_6_11, keep_candidate_vto_copy_11, keep_input0_11, keep_candidate_vto_copy_1_11, preserve11⟩ :=
    candidate_projection_step_11 rest b fit s10 words10 keep_candidate_vadd_1_10 keep_candidate_vmul_2_10 keep_candidate_vmul_3_10 keep_candidate_vmul_5_10 keep_candidate_vmul_6_10 keep_candidate_vto_copy_10 keep_input0_10
  obtain ⟨s12, trace12, words12, keep_candidate_vadd_1_12, keep_candidate_vmul_5_12, keep_candidate_vmul_6_12, keep_candidate_vto_copy_12, keep_input0_12, keep_candidate_vto_copy_1_12, keep_candidate_vto_copy_2_12, preserve12⟩ :=
    candidate_projection_step_12 rest b fit s11 words11 keep_candidate_vadd_1_11 keep_candidate_vmul_3_11 keep_candidate_vmul_5_11 keep_candidate_vmul_6_11 keep_candidate_vto_copy_11 keep_input0_11 keep_candidate_vto_copy_1_11
  obtain ⟨s13, trace13, words13, keep_candidate_vmul_5_13, keep_candidate_vmul_6_13, keep_candidate_vto_copy_13, keep_input0_13, keep_candidate_vto_copy_1_13, keep_candidate_vto_copy_2_13, keep_candidate_vto_copy_3_13, preserve13⟩ :=
    candidate_projection_step_13 rest b fit s12 words12 keep_candidate_vadd_1_12 keep_candidate_vmul_5_12 keep_candidate_vmul_6_12 keep_candidate_vto_copy_12 keep_input0_12 keep_candidate_vto_copy_1_12 keep_candidate_vto_copy_2_12
  obtain ⟨s14, trace14, words14, keep_candidate_vmul_6_14, keep_candidate_vto_copy_14, keep_input0_14, keep_candidate_vto_copy_1_14, keep_candidate_vto_copy_2_14, keep_candidate_vto_copy_3_14, keep_candidate_vto_copy_4_14, preserve14⟩ :=
    candidate_projection_step_14 rest b fit s13 words13 keep_candidate_vmul_5_13 keep_candidate_vmul_6_13 keep_candidate_vto_copy_13 keep_input0_13 keep_candidate_vto_copy_1_13 keep_candidate_vto_copy_2_13 keep_candidate_vto_copy_3_13
  obtain ⟨s15, trace15, words15, keep_candidate_vto_copy_15, keep_input0_15, keep_candidate_vto_copy_1_15, keep_candidate_vto_copy_2_15, keep_candidate_vto_copy_3_15, keep_candidate_vto_copy_4_15, keep_candidate_vto_copy_5_15, preserve15⟩ :=
    candidate_projection_step_15 rest b fit s14 words14 keep_candidate_vmul_6_14 keep_candidate_vto_copy_14 keep_input0_14 keep_candidate_vto_copy_1_14 keep_candidate_vto_copy_2_14 keep_candidate_vto_copy_3_14 keep_candidate_vto_copy_4_14
  refine ⟨s15,trace10.concat (trace11.concat (trace12.concat (trace13.concat (trace14.concat (trace15))))),keep_candidate_vto_copy_15,keep_candidate_vto_copy_1_15,keep_candidate_vto_copy_2_15,keep_candidate_vto_copy_3_15,keep_candidate_vto_copy_4_15,keep_candidate_vto_copy_5_15,words15,keep_input0_15, ?_⟩
  intro i
  exact (preserve15 i).trans ((preserve14 i).trans ((preserve13 i).trans ((preserve12 i).trans ((preserve11 i).trans (preserve10 i)))))

#axiomsClean candidate_projection_chunk1

theorem candidate_chunk1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vadd : MemoryAs s "candidate_vadd" 256 (fun i => fp one32))
    (mem_candidate_vadd_1 : MemoryAs s "candidate_vadd_1" 256 (fun i => fp one32))
    (mem_candidate_vmul_2 : MemoryAs s "candidate_vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_candidate_vmul_3 : MemoryAs s "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_candidate_vmul_5 : MemoryAs s "candidate_vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_candidate_vmul_6 : MemoryAs s "candidate_vmul_6" 524288 (fun i => fp zero32))
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate10.surfaceBody ++
      candidate11.surfaceBody ++
      candidate12.surfaceBody ++
      candidate13.surfaceBody ++
      candidate14.surfaceBody ++
      candidate15.surfaceBody) s t ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  obtain ⟨t, ran, mem_candidate_vto_copy, mem_candidate_vto_copy_1, mem_candidate_vto_copy_2, mem_candidate_vto_copy_3, mem_candidate_vto_copy_4, mem_candidate_vto_copy_5, mem_candidate_vto_copy_6, mem_input0, _⟩ :=
    candidate_projection_chunk1 rest b (projection_fits fit) s mem_candidate_vadd mem_candidate_vadd_1 mem_candidate_vmul_2 mem_candidate_vmul_3 mem_candidate_vmul_5 mem_candidate_vmul_6 mem_candidate_vto_copy mem_input0
  exact ⟨t, ran, mem_candidate_vto_copy, mem_candidate_vto_copy_1, mem_candidate_vto_copy_2, mem_candidate_vto_copy_3, mem_candidate_vto_copy_4, mem_candidate_vto_copy_5, mem_candidate_vto_copy_6, mem_input0⟩

#axiomsClean candidate_chunk1

end
end VeriTile.Triton.FP.NonAbsorbWideScore
