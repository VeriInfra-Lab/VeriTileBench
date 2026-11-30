import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateCastStages0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateCastStages1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateCastStages2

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

def candidateCastPorts : List (RegionName × Nat) := [
  ("candidate_vadd", 256),
  ("candidate_vto_copy_1", 256),
  ("candidate_vmul_2", 524288),
  ("candidate_vto_copy_2", 524288),
  ("candidate_vmul_3", 163840),
  ("candidate_vto_copy_3", 163840),
  ("candidate_vadd_1", 256),
  ("candidate_vto_copy_4", 256),
  ("candidate_vmul_5", 917504),
  ("candidate_vto_copy_5", 917504),
  ("candidate_vmul_6", 1048576),
  ("candidate_vto_copy_6", 1048576)]

theorem candidate_cast_ports_declared :
    candidateCastPorts.all (fun port => decide (port ∈ regionSizes)) = Bool.true := by decide +kernel

theorem candidate_chunk1 (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidateCastPorts → n ≤ b r) (s : State Word)
    (mem_candidate_vadd : MemoryAs s "candidate_vadd" 256 (fun i => fp one32))
    (mem_candidate_vadd_1 : MemoryAs s "candidate_vadd_1" 256 (fun i => fp one32))
    (mem_candidate_vmul_2 : MemoryAs s "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)))
    (mem_candidate_vmul_3 : MemoryAs s "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (mem_candidate_vmul_5 : MemoryAs s "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)))
    (mem_candidate_vmul_6 : MemoryAs s "candidate_vmul_6" 1048576 (fun i => fp zero32))
    (mem_candidate_vto_copy : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)))
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate10.surfaceBody ++
      (candidate11.surfaceBody ++
      (candidate12.surfaceBody ++
      (candidate13.surfaceBody ++
      (candidate14.surfaceBody ++
      (candidate15.surfaceBody)))))) s t ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_1" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_2" 524288 (fun i => bf (if i/256%256=0 ∧ i%256=0 then queryWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_3" 163840 (fun i => bf (if i/512<256 ∧ i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "candidate_vto_copy_4" 256 (fun i => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s10, trace10, words10, keep_candidate_vadd_1_10, keep_candidate_vmul_2_10, keep_candidate_vmul_3_10, keep_candidate_vmul_5_10, keep_candidate_vmul_6_10, keep_candidate_vto_copy_10, keep_input0_10⟩ :=
    candidate_cast_step_10 primitive b (fit "candidate_vadd" 256 (by decide)) (fit "candidate_vto_copy_1" 256 (by decide)) s mem_candidate_vadd mem_candidate_vadd_1 mem_candidate_vmul_2 mem_candidate_vmul_3 mem_candidate_vmul_5 mem_candidate_vmul_6 mem_candidate_vto_copy mem_input0
  obtain ⟨s11, trace11, words11, keep_candidate_vadd_1_11, keep_candidate_vmul_3_11, keep_candidate_vmul_5_11, keep_candidate_vmul_6_11, keep_candidate_vto_copy_11, keep_input0_11, keep_candidate_vto_copy_1_11⟩ :=
    candidate_cast_step_11 stageModel b (fit "candidate_vmul_2" 524288 (by decide)) (fit "candidate_vto_copy_2" 524288 (by decide)) s10 words10 keep_candidate_vadd_1_10 keep_candidate_vmul_2_10 keep_candidate_vmul_3_10 keep_candidate_vmul_5_10 keep_candidate_vmul_6_10 keep_candidate_vto_copy_10 keep_input0_10
  obtain ⟨s12, trace12, words12, keep_candidate_vadd_1_12, keep_candidate_vmul_5_12, keep_candidate_vmul_6_12, keep_candidate_vto_copy_12, keep_input0_12, keep_candidate_vto_copy_1_12, keep_candidate_vto_copy_2_12⟩ :=
    candidate_cast_step_12 primitive b (fit "candidate_vmul_3" 163840 (by decide)) (fit "candidate_vto_copy_3" 163840 (by decide)) s11 words11 keep_candidate_vadd_1_11 keep_candidate_vmul_3_11 keep_candidate_vmul_5_11 keep_candidate_vmul_6_11 keep_candidate_vto_copy_11 keep_input0_11 keep_candidate_vto_copy_1_11
  obtain ⟨s13, trace13, words13, keep_candidate_vmul_5_13, keep_candidate_vmul_6_13, keep_candidate_vto_copy_13, keep_input0_13, keep_candidate_vto_copy_1_13, keep_candidate_vto_copy_2_13, keep_candidate_vto_copy_3_13⟩ :=
    candidate_cast_step_13 primitive b (fit "candidate_vadd_1" 256 (by decide)) (fit "candidate_vto_copy_4" 256 (by decide)) s12 words12 keep_candidate_vadd_1_12 keep_candidate_vmul_5_12 keep_candidate_vmul_6_12 keep_candidate_vto_copy_12 keep_input0_12 keep_candidate_vto_copy_1_12 keep_candidate_vto_copy_2_12
  obtain ⟨s14, trace14, words14, keep_candidate_vmul_6_14, keep_candidate_vto_copy_14, keep_input0_14, keep_candidate_vto_copy_1_14, keep_candidate_vto_copy_2_14, keep_candidate_vto_copy_3_14, keep_candidate_vto_copy_4_14⟩ :=
    candidate_cast_step_14 stageModel b (fit "candidate_vmul_5" 917504 (by decide)) (fit "candidate_vto_copy_5" 917504 (by decide)) s13 words13 keep_candidate_vmul_5_13 keep_candidate_vmul_6_13 keep_candidate_vto_copy_13 keep_input0_13 keep_candidate_vto_copy_1_13 keep_candidate_vto_copy_2_13 keep_candidate_vto_copy_3_13
  obtain ⟨s15, trace15, words15, keep_candidate_vto_copy_15, keep_input0_15, keep_candidate_vto_copy_1_15, keep_candidate_vto_copy_2_15, keep_candidate_vto_copy_3_15, keep_candidate_vto_copy_4_15, keep_candidate_vto_copy_5_15⟩ :=
    candidate_cast_step_15 stageModel b (fit "candidate_vmul_6" 1048576 (by decide)) (fit "candidate_vto_copy_6" 1048576 (by decide)) s14 words14 keep_candidate_vmul_6_14 keep_candidate_vto_copy_14 keep_input0_14 keep_candidate_vto_copy_1_14 keep_candidate_vto_copy_2_14 keep_candidate_vto_copy_3_14 keep_candidate_vto_copy_4_14
  exact ⟨s15,trace10.concat (trace11.concat (trace12.concat (trace13.concat (trace14.concat (trace15))))),keep_candidate_vto_copy_15,keep_candidate_vto_copy_1_15,keep_candidate_vto_copy_2_15,keep_candidate_vto_copy_3_15,keep_candidate_vto_copy_4_15,keep_candidate_vto_copy_5_15,words15,keep_input0_15⟩

#axiomsClean candidate_chunk1

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
