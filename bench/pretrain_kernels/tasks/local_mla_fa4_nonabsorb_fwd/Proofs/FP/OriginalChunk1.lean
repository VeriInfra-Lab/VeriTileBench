import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionCapacity
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original10Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original11Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original12Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original13Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original14Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original15Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original16ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original17ScoreWords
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

attribute [local irreducible] runOriginal10 model ComputeKernel.surfaceBody in
private theorem original_projection_step_10_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s : State Word) (width : Nat) (fits : width ≤ 256)
    (mem_vadd : MemoryAs s "vadd" 256 (fun i => fp one32))
    : ∃ s10, Trace (model (witnessRest rest)) b (widthOriginal10 width).surfaceBody s s10 ∧
      MemoryAs s10 "vto_copy_1" width (fun i => bf one16) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy_1" ∨ width ≤ i → s10.mem r i = s.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal10 primitive width s
  exact ⟨pack.val, ⟨pack.property, safeOriginal10 primitive width s b (fit "vadd" 256 (by decide)) fits (fits.trans (fit "vto_copy_1" 256 (by decide)))⟩,
    stageWordsOriginal10 primitive width s fits mem_vadd, frameOriginal10 primitive width s⟩

#axiomsClean original_projection_step_10_at

private theorem original_projection_step_10 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vadd : MemoryAs s "vadd" 256 (fun i => fp one32))
    (mem_vadd_1 : MemoryAs s "vadd_1" 256 (fun i => fp one32))
    (mem_vmul_2 : MemoryAs s "vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_vmul_3 : MemoryAs s "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_vmul_5 : MemoryAs s "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_vmul_6 : MemoryAs s "vmul_6" 524288 (fun i => fp zero32))
    (mem_vto_copy : MemoryAs s "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    : ∃ s10, Trace (model (witnessRest rest)) b
      original10.surfaceBody s s10 ∧
      MemoryAs s10 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s10 "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s10 "vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s10 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s10 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s10 "vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s10 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      ∀ i, s10.mem "parameter7" i = s.mem "parameter7" i := by
  obtain ⟨s10, trace10, words10, frame10⟩ :=
    original_projection_step_10_at rest b fit s 256 (Nat.le_refl _) mem_vadd
  rw [widthOriginal10_exact] at trace10
  have keep_input0_10 : MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame10 (by decide) mem_input0
  have keep_vadd_1_10 : MemoryAs s10 "vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame10 (by decide) mem_vadd_1
  have keep_vmul_2_10 : MemoryAs s10 "vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame10 (by decide) mem_vmul_2
  have keep_vmul_3_10 : MemoryAs s10 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame10 (by decide) mem_vmul_3
  have keep_vmul_5_10 : MemoryAs s10 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame10 (by decide) mem_vmul_5
  have keep_vmul_6_10 : MemoryAs s10 "vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame10 (by decide) mem_vmul_6
  have keep_vto_copy_10 : MemoryAs s10 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame10 (by decide) mem_vto_copy
  exact ⟨s10, trace10, words10, keep_input0_10, keep_vadd_1_10, keep_vmul_2_10, keep_vmul_3_10, keep_vmul_5_10, keep_vmul_6_10, keep_vto_copy_10, fun i => frame10 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean original_projection_step_10

attribute [local irreducible] runOriginal11 model ComputeKernel.surfaceBody in
private theorem original_projection_step_11_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s10 : State Word) (width : Nat) (fits : width ≤ 393216)
    (keep_vmul_2_10 : MemoryAs s10 "vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    : ∃ s11, Trace (model (witnessRest rest)) b (widthOriginal11 width).surfaceBody s10 s11 ∧
      MemoryAs s11 "vto_copy_2" width (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy_2" ∨ width ≤ i → s11.mem r i = s10.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal11 primitive width s10
  exact ⟨pack.val, ⟨pack.property, safeOriginal11 primitive width s10 b (fit "vmul_2" 393216 (by decide)) fits (fits.trans (fit "vto_copy_2" 393216 (by decide)))⟩,
    stageWordsOriginal11 primitive width s10 fits keep_vmul_2_10, frameOriginal11 primitive width s10⟩

#axiomsClean original_projection_step_11_at

private theorem original_projection_step_11 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s10 : State Word)
    (words10 : MemoryAs s10 "vto_copy_1" 256 (fun i => bf one16))
    (keep_input0_10 : MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vadd_1_10 : MemoryAs s10 "vadd_1" 256 (fun i => fp one32))
    (keep_vmul_2_10 : MemoryAs s10 "vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_vmul_3_10 : MemoryAs s10 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_vmul_5_10 : MemoryAs s10 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_vmul_6_10 : MemoryAs s10 "vmul_6" 524288 (fun i => fp zero32))
    (keep_vto_copy_10 : MemoryAs s10 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    : ∃ s11, Trace (model (witnessRest rest)) b
      original11.surfaceBody s10 s11 ∧
      MemoryAs s11 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s11 "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s11 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s11 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s11 "vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s11 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s11 "vto_copy_1" 256 (fun i => bf one16) ∧
      ∀ i, s11.mem "parameter7" i = s10.mem "parameter7" i := by
  obtain ⟨s11, trace11, words11, frame11⟩ :=
    original_projection_step_11_at rest b fit s10 393216 (Nat.le_refl _) keep_vmul_2_10
  rw [widthOriginal11_exact] at trace11
  have keep_input0_11 : MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame11 (by decide) keep_input0_10
  have keep_vadd_1_11 : MemoryAs s11 "vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame11 (by decide) keep_vadd_1_10
  have keep_vmul_3_11 : MemoryAs s11 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame11 (by decide) keep_vmul_3_10
  have keep_vmul_5_11 : MemoryAs s11 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame11 (by decide) keep_vmul_5_10
  have keep_vmul_6_11 : MemoryAs s11 "vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame11 (by decide) keep_vmul_6_10
  have keep_vto_copy_11 : MemoryAs s11 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame11 (by decide) keep_vto_copy_10
  have keep_vto_copy_1_11 : MemoryAs s11 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame11 (by decide) words10
  exact ⟨s11, trace11, words11, keep_input0_11, keep_vadd_1_11, keep_vmul_3_11, keep_vmul_5_11, keep_vmul_6_11, keep_vto_copy_11, keep_vto_copy_1_11, fun i => frame11 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean original_projection_step_11

attribute [local irreducible] runOriginal12 model ComputeKernel.surfaceBody in
private theorem original_projection_step_12_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s11 : State Word) (width : Nat) (fits : width ≤ 163840)
    (keep_vmul_3_11 : MemoryAs s11 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    : ∃ s12, Trace (model (witnessRest rest)) b (widthOriginal12 width).surfaceBody s11 s12 ∧
      MemoryAs s12 "vto_copy_3" width (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy_3" ∨ width ≤ i → s12.mem r i = s11.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal12 primitive width s11
  exact ⟨pack.val, ⟨pack.property, safeOriginal12 primitive width s11 b (fit "vmul_3" 163840 (by decide)) fits (fits.trans (fit "vto_copy_3" 163840 (by decide)))⟩,
    stageWordsOriginal12 primitive width s11 fits keep_vmul_3_11, frameOriginal12 primitive width s11⟩

#axiomsClean original_projection_step_12_at

private theorem original_projection_step_12 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s11 : State Word)
    (words11 : MemoryAs s11 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_input0_11 : MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vadd_1_11 : MemoryAs s11 "vadd_1" 256 (fun i => fp one32))
    (keep_vmul_3_11 : MemoryAs s11 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_vmul_5_11 : MemoryAs s11 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_vmul_6_11 : MemoryAs s11 "vmul_6" 524288 (fun i => fp zero32))
    (keep_vto_copy_11 : MemoryAs s11 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_11 : MemoryAs s11 "vto_copy_1" 256 (fun i => bf one16))
    : ∃ s12, Trace (model (witnessRest rest)) b
      original12.surfaceBody s11 s12 ∧
      MemoryAs s12 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s12 "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s12 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s12 "vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s12 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s12 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s12 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      ∀ i, s12.mem "parameter7" i = s11.mem "parameter7" i := by
  obtain ⟨s12, trace12, words12, frame12⟩ :=
    original_projection_step_12_at rest b fit s11 163840 (Nat.le_refl _) keep_vmul_3_11
  rw [widthOriginal12_exact] at trace12
  have keep_input0_12 : MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame12 (by decide) keep_input0_11
  have keep_vadd_1_12 : MemoryAs s12 "vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame12 (by decide) keep_vadd_1_11
  have keep_vmul_5_12 : MemoryAs s12 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame12 (by decide) keep_vmul_5_11
  have keep_vmul_6_12 : MemoryAs s12 "vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame12 (by decide) keep_vmul_6_11
  have keep_vto_copy_12 : MemoryAs s12 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame12 (by decide) keep_vto_copy_11
  have keep_vto_copy_1_12 : MemoryAs s12 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame12 (by decide) keep_vto_copy_1_11
  have keep_vto_copy_2_12 : MemoryAs s12 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame12 (by decide) words11
  exact ⟨s12, trace12, words12, keep_input0_12, keep_vadd_1_12, keep_vmul_5_12, keep_vmul_6_12, keep_vto_copy_12, keep_vto_copy_1_12, keep_vto_copy_2_12, fun i => frame12 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean original_projection_step_12

attribute [local irreducible] runOriginal13 model ComputeKernel.surfaceBody in
private theorem original_projection_step_13_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s12 : State Word) (width : Nat) (fits : width ≤ 256)
    (keep_vadd_1_12 : MemoryAs s12 "vadd_1" 256 (fun i => fp one32))
    : ∃ s13, Trace (model (witnessRest rest)) b (widthOriginal13 width).surfaceBody s12 s13 ∧
      MemoryAs s13 "vto_copy_4" width (fun i => bf one16) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy_4" ∨ width ≤ i → s13.mem r i = s12.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal13 primitive width s12
  exact ⟨pack.val, ⟨pack.property, safeOriginal13 primitive width s12 b (fit "vadd_1" 256 (by decide)) fits (fits.trans (fit "vto_copy_4" 256 (by decide)))⟩,
    stageWordsOriginal13 primitive width s12 fits keep_vadd_1_12, frameOriginal13 primitive width s12⟩

#axiomsClean original_projection_step_13_at

private theorem original_projection_step_13 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s12 : State Word)
    (words12 : MemoryAs s12 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_input0_12 : MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vadd_1_12 : MemoryAs s12 "vadd_1" 256 (fun i => fp one32))
    (keep_vmul_5_12 : MemoryAs s12 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_vmul_6_12 : MemoryAs s12 "vmul_6" 524288 (fun i => fp zero32))
    (keep_vto_copy_12 : MemoryAs s12 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_12 : MemoryAs s12 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_12 : MemoryAs s12 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    : ∃ s13, Trace (model (witnessRest rest)) b
      original13.surfaceBody s12 s13 ∧
      MemoryAs s13 "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s13 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s13 "vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s13 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s13 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s13 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s13 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      ∀ i, s13.mem "parameter7" i = s12.mem "parameter7" i := by
  obtain ⟨s13, trace13, words13, frame13⟩ :=
    original_projection_step_13_at rest b fit s12 256 (Nat.le_refl _) keep_vadd_1_12
  rw [widthOriginal13_exact] at trace13
  have keep_input0_13 : MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame13 (by decide) keep_input0_12
  have keep_vmul_5_13 : MemoryAs s13 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame13 (by decide) keep_vmul_5_12
  have keep_vmul_6_13 : MemoryAs s13 "vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame13 (by decide) keep_vmul_6_12
  have keep_vto_copy_13 : MemoryAs s13 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame13 (by decide) keep_vto_copy_12
  have keep_vto_copy_1_13 : MemoryAs s13 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame13 (by decide) keep_vto_copy_1_12
  have keep_vto_copy_2_13 : MemoryAs s13 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame13 (by decide) keep_vto_copy_2_12
  have keep_vto_copy_3_13 : MemoryAs s13 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame13 (by decide) words12
  exact ⟨s13, trace13, words13, keep_input0_13, keep_vmul_5_13, keep_vmul_6_13, keep_vto_copy_13, keep_vto_copy_1_13, keep_vto_copy_2_13, keep_vto_copy_3_13, fun i => frame13 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean original_projection_step_13

attribute [local irreducible] runOriginal14 model ComputeKernel.surfaceBody in
private theorem original_projection_step_14_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s13 : State Word) (width : Nat) (fits : width ≤ 524288)
    (keep_vmul_5_13 : MemoryAs s13 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    : ∃ s14, Trace (model (witnessRest rest)) b (widthOriginal14 width).surfaceBody s13 s14 ∧
      MemoryAs s14 "vto_copy_5" width (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy_5" ∨ width ≤ i → s14.mem r i = s13.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal14 primitive width s13
  exact ⟨pack.val, ⟨pack.property, safeOriginal14 primitive width s13 b (fit "vmul_5" 524288 (by decide)) fits (fits.trans (fit "vto_copy_5" 524288 (by decide)))⟩,
    stageWordsOriginal14 primitive width s13 fits keep_vmul_5_13, frameOriginal14 primitive width s13⟩

#axiomsClean original_projection_step_14_at

private theorem original_projection_step_14 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s13 : State Word)
    (words13 : MemoryAs s13 "vto_copy_4" 256 (fun i => bf one16))
    (keep_input0_13 : MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vmul_5_13 : MemoryAs s13 "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_vmul_6_13 : MemoryAs s13 "vmul_6" 524288 (fun i => fp zero32))
    (keep_vto_copy_13 : MemoryAs s13 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_13 : MemoryAs s13 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_13 : MemoryAs s13 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_vto_copy_3_13 : MemoryAs s13 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    : ∃ s14, Trace (model (witnessRest rest)) b
      original14.surfaceBody s13 s14 ∧
      MemoryAs s14 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s14 "vmul_6" 524288 (fun i => fp zero32) ∧
      MemoryAs s14 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s14 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s14 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s14 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s14 "vto_copy_4" 256 (fun i => bf one16) ∧
      ∀ i, s14.mem "parameter7" i = s13.mem "parameter7" i := by
  obtain ⟨s14, trace14, words14, frame14⟩ :=
    original_projection_step_14_at rest b fit s13 524288 (Nat.le_refl _) keep_vmul_5_13
  rw [widthOriginal14_exact] at trace14
  have keep_input0_14 : MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame14 (by decide) keep_input0_13
  have keep_vmul_6_14 : MemoryAs s14 "vmul_6" 524288 (fun i => fp zero32) :=
    memory_preserve frame14 (by decide) keep_vmul_6_13
  have keep_vto_copy_14 : MemoryAs s14 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame14 (by decide) keep_vto_copy_13
  have keep_vto_copy_1_14 : MemoryAs s14 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame14 (by decide) keep_vto_copy_1_13
  have keep_vto_copy_2_14 : MemoryAs s14 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame14 (by decide) keep_vto_copy_2_13
  have keep_vto_copy_3_14 : MemoryAs s14 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame14 (by decide) keep_vto_copy_3_13
  have keep_vto_copy_4_14 : MemoryAs s14 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame14 (by decide) words13
  exact ⟨s14, trace14, words14, keep_input0_14, keep_vmul_6_14, keep_vto_copy_14, keep_vto_copy_1_14, keep_vto_copy_2_14, keep_vto_copy_3_14, keep_vto_copy_4_14, fun i => frame14 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean original_projection_step_14

attribute [local irreducible] runOriginal15 model ComputeKernel.surfaceBody in
private theorem original_projection_step_15_at (rest : Algebra Word) (b : RegionName → Nat) (fit : ProjectionFits b)
    (s14 : State Word) (width : Nat) (fits : width ≤ 524288)
    (keep_vmul_6_14 : MemoryAs s14 "vmul_6" 524288 (fun i => fp zero32))
    : ∃ s15, Trace (model (witnessRest rest)) b (widthOriginal15 width).surfaceBody s14 s15 ∧
      MemoryAs s15 "vto_copy_6" width (fun i => bf plus16) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy_6" ∨ width ≤ i → s15.mem r i = s14.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal15 primitive width s14
  exact ⟨pack.val, ⟨pack.property, safeOriginal15 primitive width s14 b (fit "vmul_6" 524288 (by decide)) fits (fits.trans (fit "vto_copy_6" 524288 (by decide)))⟩,
    stageWordsOriginal15 primitive width s14 fits keep_vmul_6_14, frameOriginal15 primitive width s14⟩

#axiomsClean original_projection_step_15_at

private theorem original_projection_step_15 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ProjectionFits b) (s14 : State Word)
    (words14 : MemoryAs s14 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_input0_14 : MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vmul_6_14 : MemoryAs s14 "vmul_6" 524288 (fun i => fp zero32))
    (keep_vto_copy_14 : MemoryAs s14 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_14 : MemoryAs s14 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_14 : MemoryAs s14 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_vto_copy_3_14 : MemoryAs s14 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_4_14 : MemoryAs s14 "vto_copy_4" 256 (fun i => bf one16))
    : ∃ s15, Trace (model (witnessRest rest)) b
      original15.surfaceBody s14 s15 ∧
      MemoryAs s15 "vto_copy_6" 524288 (fun i => bf plus16) ∧
      MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s15 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s15 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s15 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s15 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s15 "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s15 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      ∀ i, s15.mem "parameter7" i = s14.mem "parameter7" i := by
  obtain ⟨s15, trace15, words15, frame15⟩ :=
    original_projection_step_15_at rest b fit s14 524288 (Nat.le_refl _) keep_vmul_6_14
  rw [widthOriginal15_exact] at trace15
  have keep_input0_15 : MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame15 (by decide) keep_input0_14
  have keep_vto_copy_15 : MemoryAs s15 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame15 (by decide) keep_vto_copy_14
  have keep_vto_copy_1_15 : MemoryAs s15 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame15 (by decide) keep_vto_copy_1_14
  have keep_vto_copy_2_15 : MemoryAs s15 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame15 (by decide) keep_vto_copy_2_14
  have keep_vto_copy_3_15 : MemoryAs s15 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame15 (by decide) keep_vto_copy_3_14
  have keep_vto_copy_4_15 : MemoryAs s15 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame15 (by decide) keep_vto_copy_4_14
  have keep_vto_copy_5_15 : MemoryAs s15 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame15 (by decide) words14
  exact ⟨s15, trace15, words15, keep_input0_15, keep_vto_copy_15, keep_vto_copy_1_15, keep_vto_copy_2_15, keep_vto_copy_3_15, keep_vto_copy_4_15, keep_vto_copy_5_15, fun i => frame15 "parameter7" i (Or.inl (by decide))⟩

#axiomsClean original_projection_step_15

attribute [local irreducible] runOriginal16 model ComputeKernel.surfaceBody in
private theorem original_projection_step_16_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s15 : State Word) (width : Nat) (fits : width ≤ 16384)
    : ∃ s16, Trace (model (witnessRest rest)) b (widthOriginal16 width).surfaceBody s15 s16 ∧
      MemoryAs s16 "vtriu" width (fun a=>predicate (causalOff a)) ∧
      (∀ (r : RegionName) i, r ≠ "vtriu" ∨ width ≤ i → s16.mem r i = s15.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal16 primitive width s15
  exact ⟨pack.val, ⟨pack.property, safeOriginal16 primitive width s15 b fits (fits.trans (fit "vtriu" 16384 (by decide)))⟩,
    stageWordsOriginal16 primitive width s15 fits, frameOriginal16 primitive width s15⟩

#axiomsClean original_projection_step_16_at

private theorem original_projection_step_16 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : Fits b) (s15 : State Word)
    (words15 : MemoryAs s15 "vto_copy_6" 524288 (fun i => bf plus16))
    (keep_input0_15 : MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vto_copy_15 : MemoryAs s15 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_15 : MemoryAs s15 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_15 : MemoryAs s15 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_vto_copy_3_15 : MemoryAs s15 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_4_15 : MemoryAs s15 "vto_copy_4" 256 (fun i => bf one16))
    (keep_vto_copy_5_15 : MemoryAs s15 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    : ∃ s16, Trace (model (witnessRest rest)) b
      original16.surfaceBody s15 s16 ∧
      MemoryAs s16 "vtriu" 16384 (fun a=>predicate (causalOff a)) ∧
      MemoryAs s16 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s16 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s16 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s16 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s16 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s16 "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s16 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs s16 "vto_copy_6" 524288 (fun i => bf plus16) := by
  obtain ⟨s16, trace16, words16, frame16⟩ :=
    original_projection_step_16_at rest b fit s15 16384 (Nat.le_refl _)
  rw [widthOriginal16_exact] at trace16
  have keep_input0_16 : MemoryAs s16 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame16 (by decide) keep_input0_15
  have keep_vto_copy_16 : MemoryAs s16 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_15
  have keep_vto_copy_1_16 : MemoryAs s16 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame16 (by decide) keep_vto_copy_1_15
  have keep_vto_copy_2_16 : MemoryAs s16 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_2_15
  have keep_vto_copy_3_16 : MemoryAs s16 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_3_15
  have keep_vto_copy_4_16 : MemoryAs s16 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame16 (by decide) keep_vto_copy_4_15
  have keep_vto_copy_5_16 : MemoryAs s16 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_5_15
  have keep_vto_copy_6_16 : MemoryAs s16 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame16 (by decide) words15
  exact ⟨s16, trace16, words16, keep_input0_16, keep_vto_copy_16, keep_vto_copy_1_16, keep_vto_copy_2_16, keep_vto_copy_3_16, keep_vto_copy_4_16, keep_vto_copy_5_16, keep_vto_copy_6_16⟩

#axiomsClean original_projection_step_16

attribute [local irreducible] runOriginal17 model ComputeKernel.surfaceBody in
private theorem original_projection_step_17_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s16 : State Word) (width : Nat) (fits : width ≤ 32768)
    (words16 : MemoryAs s16 "vtriu" 16384 (fun a=>predicate (causalOff a)))
    : ∃ s17, Trace (model (witnessRest rest)) b (widthOriginal17 width).surfaceBody s16 s17 ∧
      MemoryAs s17 "vmasked_fill" width (fun a=>bf (oldCausalWord a)) ∧
      (∀ (r : RegionName) i, r ≠ "vmasked_fill" ∨ width ≤ i → s17.mem r i = s16.mem r i) := by
  let primitive := witnessRest rest
  let pack := runOriginal17 primitive width s16
  exact ⟨pack.val, ⟨pack.property, safeOriginal17 primitive width s16 b (fit "vtriu" 16384 (by decide)) fits (fits.trans (fit "vmasked_fill" 32768 (by decide)))⟩,
    stageWordsOriginal17 primitive width s16 fits words16, frameOriginal17 primitive width s16⟩

#axiomsClean original_projection_step_17_at

private theorem original_projection_step_17 (rest : Algebra Word) (b : RegionName → Nat)
    (fit : Fits b) (s16 : State Word)
    (words16 : MemoryAs s16 "vtriu" 16384 (fun a=>predicate (causalOff a)))
    (keep_input0_16 : MemoryAs s16 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vto_copy_16 : MemoryAs s16 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_16 : MemoryAs s16 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_16 : MemoryAs s16 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_vto_copy_3_16 : MemoryAs s16 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_4_16 : MemoryAs s16 "vto_copy_4" 256 (fun i => bf one16))
    (keep_vto_copy_5_16 : MemoryAs s16 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_vto_copy_6_16 : MemoryAs s16 "vto_copy_6" 524288 (fun i => bf plus16))
    : ∃ s17, Trace (model (witnessRest rest)) b
      original17.surfaceBody s16 s17 ∧
      MemoryAs s17 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs s17 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s17 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s17 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s17 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s17 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s17 "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s17 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs s17 "vto_copy_6" 524288 (fun i => bf plus16) := by
  obtain ⟨s17, trace17, words17, frame17⟩ :=
    original_projection_step_17_at rest b fit s16 32768 (Nat.le_refl _) words16
  rw [widthOriginal17_exact] at trace17
  have keep_input0_17 : MemoryAs s17 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame17 (by decide) keep_input0_16
  have keep_vto_copy_17 : MemoryAs s17 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_16
  have keep_vto_copy_1_17 : MemoryAs s17 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame17 (by decide) keep_vto_copy_1_16
  have keep_vto_copy_2_17 : MemoryAs s17 "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_2_16
  have keep_vto_copy_3_17 : MemoryAs s17 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_3_16
  have keep_vto_copy_4_17 : MemoryAs s17 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame17 (by decide) keep_vto_copy_4_16
  have keep_vto_copy_5_17 : MemoryAs s17 "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_5_16
  have keep_vto_copy_6_17 : MemoryAs s17 "vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame17 (by decide) keep_vto_copy_6_16
  exact ⟨s17, trace17, words17, keep_input0_17, keep_vto_copy_17, keep_vto_copy_1_17, keep_vto_copy_2_17, keep_vto_copy_3_17, keep_vto_copy_4_17, keep_vto_copy_5_17, keep_vto_copy_6_17⟩

#axiomsClean original_projection_step_17

theorem original_projection_chunk1 (rest : Algebra Word) (b : RegionName→Nat) (fit : ProjectionFits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vadd : MemoryAs s "vadd" 256 (fun i => fp one32))
    (mem_vadd_1 : MemoryAs s "vadd_1" 256 (fun i => fp one32))
    (mem_vmul_2 : MemoryAs s "vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_vmul_3 : MemoryAs s "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_vmul_5 : MemoryAs s "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_vmul_6 : MemoryAs s "vmul_6" 524288 (fun i => fp zero32))
    (mem_vto_copy : MemoryAs s "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original10.surfaceBody ++
      original11.surfaceBody ++
      original12.surfaceBody ++
      original13.surfaceBody ++
      original14.surfaceBody ++
      original15.surfaceBody) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) ∧
      ∀ i, t.mem "parameter7" i = s.mem "parameter7" i := by
  obtain ⟨s10, trace10, words10, keep_input0_10, keep_vadd_1_10, keep_vmul_2_10, keep_vmul_3_10, keep_vmul_5_10, keep_vmul_6_10, keep_vto_copy_10, preserve10⟩ :=
    original_projection_step_10 rest b fit s mem_input0 mem_vadd mem_vadd_1 mem_vmul_2 mem_vmul_3 mem_vmul_5 mem_vmul_6 mem_vto_copy
  obtain ⟨s11, trace11, words11, keep_input0_11, keep_vadd_1_11, keep_vmul_3_11, keep_vmul_5_11, keep_vmul_6_11, keep_vto_copy_11, keep_vto_copy_1_11, preserve11⟩ :=
    original_projection_step_11 rest b fit s10 words10 keep_input0_10 keep_vadd_1_10 keep_vmul_2_10 keep_vmul_3_10 keep_vmul_5_10 keep_vmul_6_10 keep_vto_copy_10
  obtain ⟨s12, trace12, words12, keep_input0_12, keep_vadd_1_12, keep_vmul_5_12, keep_vmul_6_12, keep_vto_copy_12, keep_vto_copy_1_12, keep_vto_copy_2_12, preserve12⟩ :=
    original_projection_step_12 rest b fit s11 words11 keep_input0_11 keep_vadd_1_11 keep_vmul_3_11 keep_vmul_5_11 keep_vmul_6_11 keep_vto_copy_11 keep_vto_copy_1_11
  obtain ⟨s13, trace13, words13, keep_input0_13, keep_vmul_5_13, keep_vmul_6_13, keep_vto_copy_13, keep_vto_copy_1_13, keep_vto_copy_2_13, keep_vto_copy_3_13, preserve13⟩ :=
    original_projection_step_13 rest b fit s12 words12 keep_input0_12 keep_vadd_1_12 keep_vmul_5_12 keep_vmul_6_12 keep_vto_copy_12 keep_vto_copy_1_12 keep_vto_copy_2_12
  obtain ⟨s14, trace14, words14, keep_input0_14, keep_vmul_6_14, keep_vto_copy_14, keep_vto_copy_1_14, keep_vto_copy_2_14, keep_vto_copy_3_14, keep_vto_copy_4_14, preserve14⟩ :=
    original_projection_step_14 rest b fit s13 words13 keep_input0_13 keep_vmul_5_13 keep_vmul_6_13 keep_vto_copy_13 keep_vto_copy_1_13 keep_vto_copy_2_13 keep_vto_copy_3_13
  obtain ⟨s15, trace15, words15, keep_input0_15, keep_vto_copy_15, keep_vto_copy_1_15, keep_vto_copy_2_15, keep_vto_copy_3_15, keep_vto_copy_4_15, keep_vto_copy_5_15, preserve15⟩ :=
    original_projection_step_15 rest b fit s14 words14 keep_input0_14 keep_vmul_6_14 keep_vto_copy_14 keep_vto_copy_1_14 keep_vto_copy_2_14 keep_vto_copy_3_14 keep_vto_copy_4_14
  refine ⟨s15,trace10.concat (trace11.concat (trace12.concat (trace13.concat (trace14.concat (trace15))))),keep_input0_15,keep_vto_copy_15,keep_vto_copy_1_15,keep_vto_copy_2_15,keep_vto_copy_3_15,keep_vto_copy_4_15,keep_vto_copy_5_15,words15, ?_⟩
  intro i
  exact (preserve15 i).trans ((preserve14 i).trans ((preserve13 i).trans ((preserve12 i).trans ((preserve11 i).trans (preserve10 i)))))

#axiomsClean original_projection_chunk1

theorem original_chunk1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_vadd : MemoryAs s "vadd" 256 (fun i => fp one32))
    (mem_vadd_1 : MemoryAs s "vadd_1" 256 (fun i => fp one32))
    (mem_vmul_2 : MemoryAs s "vmul_2" 393216 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_vmul_3 : MemoryAs s "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_vmul_5 : MemoryAs s "vmul_5" 524288 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_vmul_6 : MemoryAs s "vmul_6" 524288 (fun i => fp zero32))
    (mem_vto_copy : MemoryAs s "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16))) :
    ∃ t, Trace (model (witnessRest rest)) b
      (original10.surfaceBody ++
      original11.surfaceBody ++
      original12.surfaceBody ++
      original13.surfaceBody ++
      original14.surfaceBody ++
      original15.surfaceBody ++
      original16.surfaceBody ++
      original17.surfaceBody) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs t "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_2" 393216 (fun i => bf (if i/256%192=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "vto_copy_5" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "vto_copy_6" 524288 (fun i => bf plus16) := by
  obtain ⟨s15, initialTrace, keep_input0_15, keep_vto_copy_15, keep_vto_copy_1_15,
      keep_vto_copy_2_15, keep_vto_copy_3_15, keep_vto_copy_4_15, keep_vto_copy_5_15, words15, _⟩ :=
    original_projection_chunk1 rest b (projection_fits fit) s mem_input0 mem_vadd mem_vadd_1 mem_vmul_2 mem_vmul_3 mem_vmul_5 mem_vmul_6 mem_vto_copy
  obtain ⟨s16, trace16, words16, keep_input0_16, keep_vto_copy_16, keep_vto_copy_1_16, keep_vto_copy_2_16, keep_vto_copy_3_16, keep_vto_copy_4_16, keep_vto_copy_5_16, keep_vto_copy_6_16⟩ :=
    original_projection_step_16 rest b fit s15 words15 keep_input0_15 keep_vto_copy_15 keep_vto_copy_1_15 keep_vto_copy_2_15 keep_vto_copy_3_15 keep_vto_copy_4_15 keep_vto_copy_5_15
  obtain ⟨s17, trace17, words17, keep_input0_17, keep_vto_copy_17, keep_vto_copy_1_17, keep_vto_copy_2_17, keep_vto_copy_3_17, keep_vto_copy_4_17, keep_vto_copy_5_17, keep_vto_copy_6_17⟩ :=
    original_projection_step_17 rest b fit s16 words16 keep_input0_16 keep_vto_copy_16 keep_vto_copy_1_16 keep_vto_copy_2_16 keep_vto_copy_3_16 keep_vto_copy_4_16 keep_vto_copy_5_16 keep_vto_copy_6_16
  exact ⟨s17,(initialTrace.concat (trace16.concat trace17)),keep_input0_17,words17,keep_vto_copy_17,keep_vto_copy_1_17,keep_vto_copy_2_17,keep_vto_copy_3_17,keep_vto_copy_4_17,keep_vto_copy_5_17,keep_vto_copy_6_17⟩

#axiomsClean original_chunk1

end
end VeriTile.Triton.FP.NonAbsorbWideScore
