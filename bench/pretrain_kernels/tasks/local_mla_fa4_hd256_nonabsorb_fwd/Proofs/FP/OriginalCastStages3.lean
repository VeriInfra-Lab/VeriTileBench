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

attribute [local irreducible] runOriginal16 runOriginal17

theorem original_cast_step_16 (primitive : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s15 : State Word)
    (words15 : MemoryAs s15 "vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_input0_15 : MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vto_copy_15 : MemoryAs s15 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_15 : MemoryAs s15 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_15 : MemoryAs s15 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_vto_copy_3_15 : MemoryAs s15 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_4_15 : MemoryAs s15 "vto_copy_4" 256 (fun i => bf one16))
    (keep_vto_copy_5_15 : MemoryAs s15 "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16))) :
    ∃ s16, Trace (NonAbsorbWideScore.model primitive) b original16.surfaceBody s15 s16 ∧
      MemoryAs s16 "vtriu" 16384 (fun a=>predicate (causalOff a)) ∧
      MemoryAs s16 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s16 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s16 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s16 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s16 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s16 "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s16 "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs s16 "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let pack16 := runOriginal16 primitive 16384 s15
  let s16 := pack16.val
  have trace16 : Trace (NonAbsorbWideScore.model primitive) b original16.surfaceBody s15 s16 :=
    trace_original_cast16 primitive b s15 (fit "vtriu" 16384 (by decide))
  have frame16 : ∀ (x : RegionName) (off : Nat), x≠"vtriu" ∨ 16384≤off → s16.mem x off=s15.mem x off :=
    frameOriginal16 primitive 16384 s15
  have words16 : MemoryAs s16 "vtriu" 16384 (fun a=>predicate (causalOff a)) := stageWordsOriginal16 primitive 16384 s15 (by decide)
  have keep_input0_16 : MemoryAs s16 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame16 (by decide) keep_input0_15
  have keep_vto_copy_16 : MemoryAs s16 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_15
  have keep_vto_copy_1_16 : MemoryAs s16 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame16 (by decide) keep_vto_copy_1_15
  have keep_vto_copy_2_16 : MemoryAs s16 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_2_15
  have keep_vto_copy_3_16 : MemoryAs s16 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_3_15
  have keep_vto_copy_4_16 : MemoryAs s16 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame16 (by decide) keep_vto_copy_4_15
  have keep_vto_copy_5_16 : MemoryAs s16 "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame16 (by decide) keep_vto_copy_5_15
  have keep_vto_copy_6_16 : MemoryAs s16 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame16 (by decide) words15
  exact ⟨s16,trace16,words16,keep_input0_16,keep_vto_copy_16,keep_vto_copy_1_16,keep_vto_copy_2_16,keep_vto_copy_3_16,keep_vto_copy_4_16,keep_vto_copy_5_16,keep_vto_copy_6_16⟩

#axiomsClean original_cast_step_16

theorem original_cast_step_17 (primitive : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s16 : State Word)
    (words16 : MemoryAs s16 "vtriu" 16384 (fun a=>predicate (causalOff a)))
    (keep_input0_16 : MemoryAs s16 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_vto_copy_16 : MemoryAs s16 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_1_16 : MemoryAs s16 "vto_copy_1" 256 (fun i => bf one16))
    (keep_vto_copy_2_16 : MemoryAs s16 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_vto_copy_3_16 : MemoryAs s16 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_vto_copy_4_16 : MemoryAs s16 "vto_copy_4" 256 (fun i => bf one16))
    (keep_vto_copy_5_16 : MemoryAs s16 "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_vto_copy_6_16 : MemoryAs s16 "vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ s17, Trace (NonAbsorbWideScore.model primitive) b original17.surfaceBody s16 s17 ∧
      MemoryAs s17 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) ∧
      MemoryAs s17 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s17 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s17 "vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s17 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s17 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s17 "vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s17 "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs s17 "vto_copy_6" 1048576 (fun i => bf plus16) := by
  let pack17 := runOriginal17 primitive 32768 s16
  let s17 := pack17.val
  have trace17 : Trace (NonAbsorbWideScore.model primitive) b original17.surfaceBody s16 s17 :=
    trace_original_cast17 primitive b s16 (fit "vtriu" 16384 (by decide)) (fit "vmasked_fill" 32768 (by decide))
  have frame17 : ∀ (x : RegionName) (off : Nat), x≠"vmasked_fill" ∨ 32768≤off → s17.mem x off=s16.mem x off :=
    frameOriginal17 primitive 32768 s16
  have words17 : MemoryAs s17 "vmasked_fill" 32768 (fun a=>bf (oldCausalWord a)) := stageWordsOriginal17 primitive 32768 s16 (Nat.le_refl _) words16
  have keep_input0_17 : MemoryAs s17 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame17 (by decide) keep_input0_16
  have keep_vto_copy_17 : MemoryAs s17 "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_16
  have keep_vto_copy_1_17 : MemoryAs s17 "vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame17 (by decide) keep_vto_copy_1_16
  have keep_vto_copy_2_17 : MemoryAs s17 "vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_2_16
  have keep_vto_copy_3_17 : MemoryAs s17 "vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_3_16
  have keep_vto_copy_4_17 : MemoryAs s17 "vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame17 (by decide) keep_vto_copy_4_16
  have keep_vto_copy_5_17 : MemoryAs s17 "vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame17 (by decide) keep_vto_copy_5_16
  have keep_vto_copy_6_17 : MemoryAs s17 "vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame17 (by decide) keep_vto_copy_6_16
  exact ⟨s17,trace17,words17,keep_input0_17,keep_vto_copy_17,keep_vto_copy_1_17,keep_vto_copy_2_17,keep_vto_copy_3_17,keep_vto_copy_4_17,keep_vto_copy_5_17,keep_vto_copy_6_17⟩

#axiomsClean original_cast_step_17

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
