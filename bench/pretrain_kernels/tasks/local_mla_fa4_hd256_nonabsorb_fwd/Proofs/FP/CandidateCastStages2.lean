import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateCastTrace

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

attribute [local irreducible] runCandidate14 runCandidate15

theorem candidate_cast_step_14 (primitive : Algebra Word) (b : RegionName → Nat) 
    (sourceFits : 917504 ≤ b "candidate_vmul_5") (destinationFits : 917504 ≤ b "candidate_vto_copy_5")
    (s13 : State Word)
    (words13 : MemoryAs s13 "candidate_vto_copy_4" 256 (fun i => bf one16))
    (keep_candidate_vmul_5_13 : MemoryAs s13 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_candidate_vmul_6_13 : MemoryAs s13 "candidate_vmul_6" 1048576 (fun i => fp zero32))
    (keep_candidate_vto_copy_13 : MemoryAs s13 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_13 : MemoryAs s13 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vto_copy_1_13 : MemoryAs s13 "candidate_vto_copy_1" 256 (fun i => bf one16))
    (keep_candidate_vto_copy_2_13 : MemoryAs s13 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_candidate_vto_copy_3_13 : MemoryAs s13 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16))) :
    ∃ s14, Trace (projectionModel primitive) b candidate14.surfaceBody s13 s14 ∧
      MemoryAs s14 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs s14 "candidate_vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs s14 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s14 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s14 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s14 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s14 "candidate_vto_copy_4" 256 (fun i => bf one16) := by
  let s14 := (runCandidate14 primitive 917504 s13).val
  have trace14 : Trace (projectionModel primitive) b candidate14.surfaceBody s13 s14 :=
    trace_candidate_cast_14 primitive b s13 sourceFits destinationFits
  have frame14 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_5" ∨ 917504≤off → s14.mem x off=s13.mem x off :=
    frameCandidate14 primitive 917504 s13
  have words14 : MemoryAs s14 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) := stageWordsCandidate14 primitive 917504 s13 (Nat.le_refl _) keep_candidate_vmul_5_13
  have keep_candidate_vmul_6_14 : MemoryAs s14 "candidate_vmul_6" 1048576 (fun i => fp zero32) :=
    memory_preserve frame14 (by decide) keep_candidate_vmul_6_13
  have keep_candidate_vto_copy_14 : MemoryAs s14 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_13
  have keep_input0_14 : MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame14 (by decide) keep_input0_13
  have keep_candidate_vto_copy_1_14 : MemoryAs s14 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_1_13
  have keep_candidate_vto_copy_2_14 : MemoryAs s14 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_2_13
  have keep_candidate_vto_copy_3_14 : MemoryAs s14 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame14 (by decide) keep_candidate_vto_copy_3_13
  have keep_candidate_vto_copy_4_14 : MemoryAs s14 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame14 (by decide) words13
  exact ⟨s14, trace14, words14, keep_candidate_vmul_6_14, keep_candidate_vto_copy_14, keep_input0_14, keep_candidate_vto_copy_1_14, keep_candidate_vto_copy_2_14, keep_candidate_vto_copy_3_14, keep_candidate_vto_copy_4_14⟩

#axiomsClean candidate_cast_step_14

theorem candidate_cast_step_15 (primitive : Algebra Word) (b : RegionName → Nat) 
    (sourceFits : 1048576 ≤ b "candidate_vmul_6") (destinationFits : 1048576 ≤ b "candidate_vto_copy_6")
    (s14 : State Word)
    (words14 : MemoryAs s14 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vmul_6_14 : MemoryAs s14 "candidate_vmul_6" 1048576 (fun i => fp zero32))
    (keep_candidate_vto_copy_14 : MemoryAs s14 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_14 : MemoryAs s14 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_candidate_vto_copy_1_14 : MemoryAs s14 "candidate_vto_copy_1" 256 (fun i => bf one16))
    (keep_candidate_vto_copy_2_14 : MemoryAs s14 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)))
    (keep_candidate_vto_copy_3_14 : MemoryAs s14 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)))
    (keep_candidate_vto_copy_4_14 : MemoryAs s14 "candidate_vto_copy_4" 256 (fun i => bf one16)) :
    ∃ s15, Trace (projectionModel primitive) b candidate15.surfaceBody s14 s15 ∧
      MemoryAs s15 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs s15 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s15 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s15 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s15 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s15 "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs s15 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) := by
  let s15 := (runCandidate15 primitive 1048576 s14).val
  have trace15 : Trace (projectionModel primitive) b candidate15.surfaceBody s14 s15 :=
    trace_candidate_cast_15 primitive b s14 sourceFits destinationFits
  have frame15 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_6" ∨ 1048576≤off → s15.mem x off=s14.mem x off :=
    frameCandidate15 primitive 1048576 s14
  have words15 : MemoryAs s15 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := stageWordsCandidate15 primitive 1048576 s14 (Nat.le_refl _) keep_candidate_vmul_6_14
  have keep_candidate_vto_copy_15 : MemoryAs s15 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_14
  have keep_input0_15 : MemoryAs s15 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame15 (by decide) keep_input0_14
  have keep_candidate_vto_copy_1_15 : MemoryAs s15 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_1_14
  have keep_candidate_vto_copy_2_15 : MemoryAs s15 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_2_14
  have keep_candidate_vto_copy_3_15 : MemoryAs s15 "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_3_14
  have keep_candidate_vto_copy_4_15 : MemoryAs s15 "candidate_vto_copy_4" 256 (fun i => bf one16) :=
    memory_preserve frame15 (by decide) keep_candidate_vto_copy_4_14
  have keep_candidate_vto_copy_5_15 : MemoryAs s15 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame15 (by decide) words14
  exact ⟨s15, trace15, words15, keep_candidate_vto_copy_15, keep_input0_15, keep_candidate_vto_copy_1_15, keep_candidate_vto_copy_2_15, keep_candidate_vto_copy_3_15, keep_candidate_vto_copy_4_15, keep_candidate_vto_copy_5_15⟩

#axiomsClean candidate_cast_step_15

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
