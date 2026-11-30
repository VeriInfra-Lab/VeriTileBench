import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalCastTrace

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

attribute [local irreducible] runOriginal12 runOriginal13

theorem original_cast_step_12 (primitive : Algebra Word) (b : RegionName → Nat) 
    (sourceFits : 163840 ≤ b "vmul_3") (destinationFits : 163840 ≤ b "vto_copy_3")
    (s11 : State Word)
    (words11 : MemoryAs s11 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_input0_11 : MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vadd_1_11 : MemoryAs s11 "vadd_1" 256 (fun i => fp one32))
    (keep_vmul_3_11 : MemoryAs s11 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_vmul_5_11 : MemoryAs s11 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_vmul_6_11 : MemoryAs s11 "vmul_6" 1048576 (fun i => fp zero32))
    (keep_vto_copy_11 : MemoryAs s11 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_11 : MemoryAs s11 "vto_copy_1" 256 (fun i => bf one16)) :
    ∃ s12, Trace (NonAbsorbWideScore.model primitive) b original12.surfaceBody s11 s12 ∧
      MemoryAs s12 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s12 "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s12 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s12 "vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs s12 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s12 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s12 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) := by
  let pack12 := runOriginal12 primitive 163840 s11
  let s12 := pack12.val
  have trace12 : Trace (NonAbsorbWideScore.model primitive) b original12.surfaceBody s11 s12 :=
    trace_original_cast12 primitive b s11 sourceFits destinationFits
  have frame12 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy_3" ∨ 163840≤off → s12.mem x off=s11.mem x off :=
    frameOriginal12 primitive 163840 s11
  have words12 : MemoryAs s12 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) := stageWordsOriginal12 primitive 163840 s11 (Nat.le_refl _) keep_vmul_3_11
  have keep_input0_12 : MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame12 (by decide) keep_input0_11
  have keep_vadd_1_12 : MemoryAs s12 "vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame12 (by decide) keep_vadd_1_11
  have keep_vmul_5_12 : MemoryAs s12 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame12 (by decide) keep_vmul_5_11
  have keep_vmul_6_12 : MemoryAs s12 "vmul_6" 1048576 (fun i => fp zero32) :=
    memory_preserve frame12 (by decide) keep_vmul_6_11
  have keep_vto_copy_12 : MemoryAs s12 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame12 (by decide) keep_vto_copy_11
  have keep_vto_copy_1_12 : MemoryAs s12 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame12 (by decide) keep_vto_copy_1_11
  have keep_vto_copy_2_12 : MemoryAs s12 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame12 (by decide) words11
  exact ⟨s12,trace12,words12,keep_input0_12,keep_vadd_1_12,keep_vmul_5_12,keep_vmul_6_12,keep_vto_copy_12,keep_vto_copy_1_12,keep_vto_copy_2_12⟩

#axiomsClean original_cast_step_12

theorem original_cast_step_13 (primitive : Algebra Word) (b : RegionName → Nat) 
    (sourceFits : 256 ≤ b "vadd_1") (destinationFits : 256 ≤ b "vto_copy_4")
    (s12 : State Word)
    (words12 : MemoryAs s12 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_input0_12 : MemoryAs s12 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vadd_1_12 : MemoryAs s12 "vadd_1" 256 (fun i => fp one32))
    (keep_vmul_5_12 : MemoryAs s12 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_vmul_6_12 : MemoryAs s12 "vmul_6" 1048576 (fun i => fp zero32))
    (keep_vto_copy_12 : MemoryAs s12 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_12 : MemoryAs s12 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_12 : MemoryAs s12 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16))) :
    ∃ s13, Trace (NonAbsorbWideScore.model primitive) b original13.surfaceBody s12 s13 ∧
      MemoryAs s13 "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s13 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s13 "vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs s13 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s13 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s13 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s13 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) := by
  let pack13 := runOriginal13 primitive 256 s12
  let s13 := pack13.val
  have trace13 : Trace (NonAbsorbWideScore.model primitive) b original13.surfaceBody s12 s13 :=
    trace_original_cast13 primitive b s12 sourceFits destinationFits
  have frame13 : ∀ (x : RegionName) (off : Nat), x≠"vto_copy_4" ∨ 256≤off → s13.mem x off=s12.mem x off :=
    frameOriginal13 primitive 256 s12
  have words13 : MemoryAs s13 "vto_copy_4" 256 (fun i => bf one16) := stageWordsOriginal13 primitive 256 s12 (Nat.le_refl _) keep_vadd_1_12
  have keep_input0_13 : MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame13 (by decide) keep_input0_12
  have keep_vmul_5_13 : MemoryAs s13 "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame13 (by decide) keep_vmul_5_12
  have keep_vmul_6_13 : MemoryAs s13 "vmul_6" 1048576 (fun i => fp zero32) :=
    memory_preserve frame13 (by decide) keep_vmul_6_12
  have keep_vto_copy_13 : MemoryAs s13 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame13 (by decide) keep_vto_copy_12
  have keep_vto_copy_1_13 : MemoryAs s13 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame13 (by decide) keep_vto_copy_1_12
  have keep_vto_copy_2_13 : MemoryAs s13 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame13 (by decide) keep_vto_copy_2_12
  have keep_vto_copy_3_13 : MemoryAs s13 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame13 (by decide) words12
  exact ⟨s13,trace13,words13,keep_input0_13,keep_vmul_5_13,keep_vmul_6_13,keep_vto_copy_13,keep_vto_copy_1_13,keep_vto_copy_2_13,keep_vto_copy_3_13⟩

#axiomsClean original_cast_step_13

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
