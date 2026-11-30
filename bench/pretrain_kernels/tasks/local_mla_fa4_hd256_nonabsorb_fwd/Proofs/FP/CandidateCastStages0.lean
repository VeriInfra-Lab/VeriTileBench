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

attribute [local irreducible] runCandidate10 runCandidate11

theorem candidate_cast_step_10 (primitive : Algebra Word) (b : RegionName → Nat) 
    (sourceFits : 256 ≤ b "candidate_vadd") (destinationFits : 256 ≤ b "candidate_vto_copy_1")
    (s : State Word)
    (mem_candidate_vadd : MemoryAs s "candidate_vadd" 256 (fun i => fp one32))
    (mem_candidate_vadd_1 : MemoryAs s "candidate_vadd_1" 256 (fun i => fp one32))
    (mem_candidate_vmul_2 : MemoryAs s "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_candidate_vmul_3 : MemoryAs s "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_candidate_vmul_5 : MemoryAs s "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_candidate_vmul_6 : MemoryAs s "candidate_vmul_6" 1048576 (fun i => fp zero32))
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ s10, Trace (NonAbsorbWideScore.model primitive) b candidate10.surfaceBody s s10 ∧
      MemoryAs s10 "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs s10 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s10 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs s10 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s10 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s10 "candidate_vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs s10 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)) := by
  let s10 := (runCandidate10 primitive 256 s).val
  have trace10 : Trace (NonAbsorbWideScore.model primitive) b candidate10.surfaceBody s s10 :=
    trace_candidate_cast_10 primitive b s sourceFits destinationFits
  have frame10 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_1" ∨ 256≤off → s10.mem x off=s.mem x off :=
    frameCandidate10 primitive 256 s
  have words10 : MemoryAs s10 "candidate_vto_copy_1" 256 (fun i => bf one16) := stageWordsCandidate10 primitive 256 s (Nat.le_refl _) mem_candidate_vadd
  have keep_candidate_vadd_1_10 : MemoryAs s10 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame10 (by decide) mem_candidate_vadd_1
  have keep_candidate_vmul_2_10 : MemoryAs s10 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_2
  have keep_candidate_vmul_3_10 : MemoryAs s10 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_3
  have keep_candidate_vmul_5_10 : MemoryAs s10 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_5
  have keep_candidate_vmul_6_10 : MemoryAs s10 "candidate_vmul_6" 1048576 (fun i => fp zero32) :=
    memory_preserve frame10 (by decide) mem_candidate_vmul_6
  have keep_candidate_vto_copy_10 : MemoryAs s10 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame10 (by decide) mem_candidate_vto_copy
  have keep_input0_10 : MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame10 (by decide) mem_input0
  exact ⟨s10, trace10, words10, keep_candidate_vadd_1_10, keep_candidate_vmul_2_10, keep_candidate_vmul_3_10, keep_candidate_vmul_5_10, keep_candidate_vmul_6_10, keep_candidate_vto_copy_10, keep_input0_10⟩

#axiomsClean candidate_cast_step_10

theorem candidate_cast_step_11 (primitive : Algebra Word) (b : RegionName → Nat) 
    (sourceFits : 524288 ≤ b "candidate_vmul_2") (destinationFits : 524288 ≤ b "candidate_vto_copy_2")
    (s10 : State Word)
    (words10 : MemoryAs s10 "candidate_vto_copy_1" 256 (fun i => bf one16))
    (keep_candidate_vadd_1_10 : MemoryAs s10 "candidate_vadd_1" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_10 : MemoryAs s10 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (keep_candidate_vmul_3_10 : MemoryAs s10 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_candidate_vmul_5_10 : MemoryAs s10 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (keep_candidate_vmul_6_10 : MemoryAs s10 "candidate_vmul_6" 1048576 (fun i => fp zero32))
    (keep_candidate_vto_copy_10 : MemoryAs s10 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (keep_input0_10 : MemoryAs s10 "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ s11, Trace (projectionModel primitive) b candidate11.surfaceBody s10 s11 ∧
      MemoryAs s11 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs s11 "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs s11 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs s11 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs s11 "candidate_vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs s11 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs s11 "candidate_vto_copy_1" 256 (fun i => bf one16) := by
  let s11 := (runCandidate11 primitive 524288 s10).val
  have trace11 : Trace (projectionModel primitive) b candidate11.surfaceBody s10 s11 :=
    trace_candidate_cast_11 primitive b s10 sourceFits destinationFits
  have frame11 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_2" ∨ 524288≤off → s11.mem x off=s10.mem x off :=
    frameCandidate11 primitive 524288 s10
  have words11 : MemoryAs s11 "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) := stageWordsCandidate11 primitive 524288 s10 (Nat.le_refl _) keep_candidate_vmul_2_10
  have keep_candidate_vadd_1_11 : MemoryAs s11 "candidate_vadd_1" 256 (fun i => fp one32) :=
    memory_preserve frame11 (by decide) keep_candidate_vadd_1_10
  have keep_candidate_vmul_3_11 : MemoryAs s11 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) :=
    memory_preserve frame11 (by decide) keep_candidate_vmul_3_10
  have keep_candidate_vmul_5_11 : MemoryAs s11 "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) :=
    memory_preserve frame11 (by decide) keep_candidate_vmul_5_10
  have keep_candidate_vmul_6_11 : MemoryAs s11 "candidate_vmul_6" 1048576 (fun i => fp zero32) :=
    memory_preserve frame11 (by decide) keep_candidate_vmul_6_10
  have keep_candidate_vto_copy_11 : MemoryAs s11 "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) :=
    memory_preserve frame11 (by decide) keep_candidate_vto_copy_10
  have keep_input0_11 : MemoryAs s11 "input0" 131072 (fun a=>bf (tokens a)) :=
    memory_preserve frame11 (by decide) keep_input0_10
  have keep_candidate_vto_copy_1_11 : MemoryAs s11 "candidate_vto_copy_1" 256 (fun i => bf one16) :=
    memory_preserve frame11 (by decide) words10
  exact ⟨s11, trace11, words11, keep_candidate_vadd_1_11, keep_candidate_vmul_3_11, keep_candidate_vmul_5_11, keep_candidate_vmul_6_11, keep_candidate_vto_copy_11, keep_input0_11, keep_candidate_vto_copy_1_11⟩

#axiomsClean candidate_cast_step_11

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
