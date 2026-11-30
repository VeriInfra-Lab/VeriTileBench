import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionStages0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionStages1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionStages2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionStages3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateProjectionStages4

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

private theorem candidate_projection_first (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (candidate0.surfaceBody ++ (candidate1.surfaceBody ++ (candidate2.surfaceBody ++ (candidate3.surfaceBody ++ (candidate4.surfaceBody))))) s t ∧
      MemoryAs t "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs t "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs t "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs t "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs t "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s0,trace0,words0,keep_input0_0,keep_parameter1_0,keep_parameter2_0,keep_parameter3_0,keep_parameter4_0,keep_parameter5_0,keep_parameter6_0⟩ :=
    candidate_projection_step_0 primitive b fit s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2 mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6
  obtain ⟨s1,trace1,words1,keep_input0_1,keep_parameter2_1,keep_parameter3_1,keep_parameter4_1,keep_parameter5_1,keep_parameter6_1,keep_candidate_vmul_1⟩ :=
    candidate_projection_step_1 primitive b fit s0 words0 keep_input0_0 keep_parameter1_0 keep_parameter2_0 keep_parameter3_0 keep_parameter4_0 keep_parameter5_0 keep_parameter6_0
  obtain ⟨s2,trace2,words2,keep_input0_2,keep_parameter2_2,keep_parameter3_2,keep_parameter4_2,keep_parameter5_2,keep_parameter6_2,keep_candidate_vmul_2⟩ :=
    candidate_projection_step_2 primitive b fit s1 words1 keep_input0_1 keep_parameter2_1 keep_parameter3_1 keep_parameter4_1 keep_parameter5_1 keep_parameter6_1 keep_candidate_vmul_1
  obtain ⟨s3,trace3,words3,keep_input0_3,keep_parameter3_3,keep_parameter4_3,keep_parameter5_3,keep_parameter6_3,keep_candidate_vmul_3,keep_candidate_vadd_3⟩ :=
    candidate_projection_step_3 stageModel b fit s2 words2 keep_input0_2 keep_parameter2_2 keep_parameter3_2 keep_parameter4_2 keep_parameter5_2 keep_parameter6_2 keep_candidate_vmul_2
  obtain ⟨s4,trace4,words4,keep_input0_4,keep_parameter4_4,keep_parameter5_4,keep_parameter6_4,keep_candidate_vmul_4,keep_candidate_vadd_4,keep_candidate_vmul_2_4⟩ :=
    candidate_projection_step_4 primitive b fit s3 words3 keep_input0_3 keep_parameter3_3 keep_parameter4_3 keep_parameter5_3 keep_parameter6_3 keep_candidate_vmul_3 keep_candidate_vadd_3
  exact ⟨s4, trace0.concat (trace1.concat (trace2.concat (trace3.concat trace4))),
    words4, keep_input0_4, keep_parameter4_4, keep_parameter5_4, keep_parameter6_4, keep_candidate_vmul_4, keep_candidate_vadd_4, keep_candidate_vmul_2_4⟩

#axiomsClean candidate_projection_first


private theorem candidate_projection_second (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s4 : State Word)
    (words4 : MemoryAs s4 "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_input0_4 : MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter4_4 : MemoryAs s4 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_4 : MemoryAs s4 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_4 : MemoryAs s4 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_candidate_vmul_4 : MemoryAs s4 "candidate_vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_candidate_vadd_4 : MemoryAs s4 "candidate_vadd" 256 (fun i => fp one32))
    (keep_candidate_vmul_2_4 : MemoryAs s4 "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (candidate5.surfaceBody ++ (candidate6.surfaceBody ++ (candidate7.surfaceBody ++ (candidate8.surfaceBody ++ (candidate9.surfaceBody))))) s4 t ∧
      MemoryAs t "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s5,trace5,words5,keep_input0_5,keep_parameter5_5,keep_parameter6_5,keep_candidate_vmul_5,keep_candidate_vadd_5,keep_candidate_vmul_2_5,keep_candidate_vmul_3_5⟩ :=
    candidate_projection_step_5 primitive b fit s4 words4 keep_input0_4 keep_parameter4_4 keep_parameter5_4 keep_parameter6_4 keep_candidate_vmul_4 keep_candidate_vadd_4 keep_candidate_vmul_2_4
  obtain ⟨s6,trace6,words6,keep_input0_6,keep_parameter5_6,keep_parameter6_6,keep_candidate_vmul_6,keep_candidate_vadd_6,keep_candidate_vmul_2_6,keep_candidate_vmul_3_6⟩ :=
    candidate_projection_step_6 primitive b fit s5 words5 keep_input0_5 keep_parameter5_5 keep_parameter6_5 keep_candidate_vmul_5 keep_candidate_vadd_5 keep_candidate_vmul_2_5 keep_candidate_vmul_3_5
  obtain ⟨s7,trace7,words7,keep_input0_7,keep_parameter6_7,keep_candidate_vmul_7,keep_candidate_vadd_7,keep_candidate_vmul_2_7,keep_candidate_vmul_3_7,keep_candidate_vadd_1_7⟩ :=
    candidate_projection_step_7 stageModel b fit s6 words6 keep_input0_6 keep_parameter5_6 keep_parameter6_6 keep_candidate_vmul_6 keep_candidate_vadd_6 keep_candidate_vmul_2_6 keep_candidate_vmul_3_6
  obtain ⟨s8,trace8,words8,keep_input0_8,keep_candidate_vmul_8,keep_candidate_vadd_8,keep_candidate_vmul_2_8,keep_candidate_vmul_3_8,keep_candidate_vadd_1_8,keep_candidate_vmul_5_8⟩ :=
    candidate_projection_step_8 stageModel b fit s7 words7 keep_input0_7 keep_parameter6_7 keep_candidate_vmul_7 keep_candidate_vadd_7 keep_candidate_vmul_2_7 keep_candidate_vmul_3_7 keep_candidate_vadd_1_7
  obtain ⟨s9,trace9,words9,keep_input0_9,keep_candidate_vadd_9,keep_candidate_vmul_2_9,keep_candidate_vmul_3_9,keep_candidate_vadd_1_9,keep_candidate_vmul_5_9,keep_candidate_vmul_6_9⟩ :=
    candidate_projection_step_9 primitive b fit s8 words8 keep_input0_8 keep_candidate_vmul_8 keep_candidate_vadd_8 keep_candidate_vmul_2_8 keep_candidate_vmul_3_8 keep_candidate_vadd_1_8 keep_candidate_vmul_5_8
  exact ⟨s9, trace5.concat (trace6.concat (trace7.concat (trace8.concat trace9))),
    keep_candidate_vadd_9, keep_candidate_vadd_1_9, keep_candidate_vmul_2_9, keep_candidate_vmul_3_9, keep_candidate_vmul_5_9, keep_candidate_vmul_6_9, words9, keep_input0_9⟩

#axiomsClean candidate_projection_second

theorem candidate_projection_prefix (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ candidateProjectionPorts → n ≤ b r) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate0.surfaceBody ++
      (candidate1.surfaceBody ++
      (candidate2.surfaceBody ++
      (candidate3.surfaceBody ++
      (candidate4.surfaceBody ++
      (candidate5.surfaceBody ++
      (candidate6.surfaceBody ++
      (candidate7.surfaceBody ++
      (candidate8.surfaceBody ++
      (candidate9.surfaceBody)))))))))) s t ∧
      MemoryAs t "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  obtain ⟨s4, first, words4, keep_input0_4, keep_parameter4_4, keep_parameter5_4, keep_parameter6_4, keep_candidate_vmul_4, keep_candidate_vadd_4, keep_candidate_vmul_2_4⟩ :=
    candidate_projection_first rest b fit s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2 mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6
  obtain ⟨s9, second, keep_candidate_vadd_9, keep_candidate_vadd_1_9, keep_candidate_vmul_2_9, keep_candidate_vmul_3_9, keep_candidate_vmul_5_9, keep_candidate_vmul_6_9, words9, keep_input0_9⟩ :=
    candidate_projection_second rest b fit s4 words4 keep_input0_4 keep_parameter4_4 keep_parameter5_4 keep_parameter6_4 keep_candidate_vmul_4 keep_candidate_vadd_4 keep_candidate_vmul_2_4
  refine ⟨s9, ?_, keep_candidate_vadd_9, keep_candidate_vadd_1_9, keep_candidate_vmul_2_9, keep_candidate_vmul_3_9, keep_candidate_vmul_5_9, keep_candidate_vmul_6_9, words9, keep_input0_9⟩
  simpa only [List.append_assoc] using first.concat second


private theorem candidate_projection_ports_declared :
    candidateProjectionPorts.all (fun port => decide (port ∈ regionSizes)) = Bool.true := by decide +kernel

theorem candidate_chunk0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate0.surfaceBody ++
      (candidate1.surfaceBody ++
      (candidate2.surfaceBody ++
      (candidate3.surfaceBody ++
      (candidate4.surfaceBody ++
      (candidate5.surfaceBody ++
      (candidate6.surfaceBody ++
      (candidate7.surfaceBody ++
      (candidate8.surfaceBody ++
      (candidate9.surfaceBody)))))))))) s t ∧
      MemoryAs t "candidate_vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "candidate_vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "candidate_vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "candidate_vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs t "candidate_vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) := by
  have localFit (r : RegionName) (n : Nat) (listed : (r,n) ∈ candidateProjectionPorts) : n ≤ b r :=
    fit r n (of_decide_eq_true (List.all_eq_true.mp candidate_projection_ports_declared (r,n) listed))
  exact candidate_projection_prefix rest b localFit s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2 mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6

#axiomsClean candidate_projection_prefix

#axiomsClean candidate_chunk0

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
