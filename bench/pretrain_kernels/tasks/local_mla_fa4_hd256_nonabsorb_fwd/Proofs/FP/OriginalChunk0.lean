import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionStages0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionStages1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionStages2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionStages3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.OriginalProjectionStages4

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

private theorem original_projection_first (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ b r) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (original0.surfaceBody ++ (original1.surfaceBody ++ (original2.surfaceBody ++ (original3.surfaceBody ++ (original4.surfaceBody))))) s t ∧
      MemoryAs t "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "parameter4" 256 (fun i=> fp zero32) ∧
      MemoryAs t "parameter5" 917504 (fun i=> fp (keyHeads i)) ∧
      MemoryAs t "parameter6" 1048576 (fun i=> fp zero32) ∧
      MemoryAs t "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)) ∧
      MemoryAs t "vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) := by
  obtain ⟨s0, trace0, words0, keep_input0_0, keep_parameter1_0, keep_parameter2_0, keep_parameter3_0, keep_parameter4_0, keep_parameter5_0, keep_parameter6_0⟩ :=
    original_projection_step_00 (projectionRest (witnessRest rest)) b fit s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2
      mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6
  obtain ⟨s1, trace1, words1, keep_input0_1, keep_parameter2_1, keep_parameter3_1, keep_parameter4_1, keep_parameter5_1, keep_parameter6_1, keep_vmul_1⟩ :=
    original_projection_step_01 (projectionRest (witnessRest rest)) b fit s0 words0 keep_input0_0 keep_parameter1_0 keep_parameter2_0 keep_parameter3_0 keep_parameter4_0 keep_parameter5_0 keep_parameter6_0
  obtain ⟨s2, trace2, words2, keep_input0_2, keep_parameter2_2, keep_parameter3_2, keep_parameter4_2, keep_parameter5_2, keep_parameter6_2, keep_vmul_2⟩ :=
    original_projection_step_02 (projectionRest (witnessRest rest)) b fit s1 words1 keep_input0_1 keep_parameter2_1 keep_parameter3_1 keep_parameter4_1 keep_parameter5_1 keep_parameter6_1 keep_vmul_1
  obtain ⟨s3, trace3, words3, keep_input0_3, keep_parameter3_3, keep_parameter4_3, keep_parameter5_3, keep_parameter6_3, keep_vmul_3, keep_vadd_3⟩ :=
    original_projection_step_03 (witnessRest rest) b fit s2 words2 keep_input0_2 keep_parameter2_2 keep_parameter3_2 keep_parameter4_2 keep_parameter5_2 keep_parameter6_2 keep_vmul_2
  obtain ⟨s4, trace4, words4, keep_input0_4, keep_parameter4_4, keep_parameter5_4, keep_parameter6_4, keep_vmul_4, keep_vadd_4, keep_vmul_2_4⟩ :=
    original_projection_step_04 (projectionRest (witnessRest rest)) b fit s3 words3 keep_input0_3 keep_parameter3_3 keep_parameter4_3 keep_parameter5_3 keep_parameter6_3 keep_vmul_3 keep_vadd_3
  exact ⟨s4, trace0.concat (trace1.concat (trace2.concat (trace3.concat trace4))),
    words4, keep_input0_4, keep_parameter4_4, keep_parameter5_4, keep_parameter6_4, keep_vmul_4, keep_vadd_4, keep_vmul_2_4⟩

#axiomsClean original_projection_first

private theorem original_projection_second (rest : Algebra Word) (b : RegionName → Nat)
    (fit : ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ b r) (s4 : State Word)
    (words4 : MemoryAs s4 "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)))
    (keep_input0_4 : MemoryAs s4 "input0" 131072 (fun a=>bf (tokens a)))
    (keep_parameter4_4 : MemoryAs s4 "parameter4" 256 (fun i=> fp zero32))
    (keep_parameter5_4 : MemoryAs s4 "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (keep_parameter6_4 : MemoryAs s4 "parameter6" 1048576 (fun i=> fp zero32))
    (keep_vmul_4 : MemoryAs s4 "vmul" 131072 (fun i => fp (FP.mul .ieeeValue (queryProjection i) projectionScale)))
    (keep_vadd_4 : MemoryAs s4 "vadd" 256 (fun i => fp one32))
    (keep_vmul_2_4 : MemoryAs s4 "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (original5.surfaceBody ++ (original6.surfaceBody ++ (original7.surfaceBody ++ (original8.surfaceBody ++ (original9.surfaceBody))))) s4 t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs t "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) := by
  obtain ⟨s5, trace5, words5, keep_input0_5, keep_parameter5_5, keep_parameter6_5, keep_vmul_5, keep_vadd_5, keep_vmul_2_5, keep_vmul_3_5⟩ :=
    original_projection_step_05 (projectionRest (witnessRest rest)) b fit s4 words4 keep_input0_4 keep_parameter4_4 keep_parameter5_4
      keep_parameter6_4 keep_vmul_4 keep_vadd_4 keep_vmul_2_4
  obtain ⟨s6, trace6, words6, keep_input0_6, keep_parameter5_6, keep_parameter6_6, keep_vmul_6, keep_vadd_6, keep_vmul_2_6, keep_vmul_3_6⟩ :=
    original_projection_step_06 (projectionRest (witnessRest rest)) b fit s5 words5 keep_input0_5 keep_parameter5_5 keep_parameter6_5 keep_vmul_5 keep_vadd_5 keep_vmul_2_5 keep_vmul_3_5
  obtain ⟨s7, trace7, words7, keep_input0_7, keep_parameter6_7, keep_vmul_7, keep_vadd_7, keep_vmul_2_7, keep_vmul_3_7, keep_vadd_1_7⟩ :=
    original_projection_step_07 (witnessRest rest) b fit s6 words6 keep_input0_6 keep_parameter5_6 keep_parameter6_6 keep_vmul_6 keep_vadd_6 keep_vmul_2_6 keep_vmul_3_6
  obtain ⟨s8, trace8, words8, keep_input0_8, keep_vmul_8, keep_vadd_8, keep_vmul_2_8, keep_vmul_3_8, keep_vadd_1_8, keep_vmul_5_8⟩ :=
    original_projection_step_08 (witnessRest rest) b fit s7 words7 keep_input0_7 keep_parameter6_7 keep_vmul_7 keep_vadd_7 keep_vmul_2_7 keep_vmul_3_7 keep_vadd_1_7
  obtain ⟨s9, trace9, words9, keep_input0_9, keep_vadd_9, keep_vmul_2_9, keep_vmul_3_9, keep_vadd_1_9, keep_vmul_5_9, keep_vmul_6_9⟩ :=
    original_projection_step_09 (projectionRest (witnessRest rest)) b fit s8 words8 keep_input0_8 keep_vmul_8 keep_vadd_8 keep_vmul_2_8 keep_vmul_3_8 keep_vadd_1_8 keep_vmul_5_8
  exact ⟨s9, trace5.concat (trace6.concat (trace7.concat (trace8.concat trace9))),
    keep_input0_9, keep_vadd_9, keep_vadd_1_9, keep_vmul_2_9, keep_vmul_3_9, keep_vmul_5_9, keep_vmul_6_9, words9⟩

#axiomsClean original_projection_second

theorem original_projection_prefix (rest : Algebra Word) (b : RegionName→Nat) (fit : ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ b r) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original0.surfaceBody ++
      (original1.surfaceBody ++
      (original2.surfaceBody ++
      (original3.surfaceBody ++
      (original4.surfaceBody ++
      (original5.surfaceBody ++
      (original6.surfaceBody ++
      (original7.surfaceBody ++
      (original8.surfaceBody ++
      (original9.surfaceBody)))))))))) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs t "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) := by
  obtain ⟨s4, first, words4, keep_input0_4, keep_parameter4_4, keep_parameter5_4, keep_parameter6_4, keep_vmul_4, keep_vadd_4, keep_vmul_2_4⟩ :=
    original_projection_first rest b fit s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2 mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6
  obtain ⟨s9, second, keep_input0_9, keep_vadd_9, keep_vadd_1_9, keep_vmul_2_9, keep_vmul_3_9, keep_vmul_5_9, keep_vmul_6_9, words9⟩ :=
    original_projection_second rest b fit s4 words4 keep_input0_4 keep_parameter4_4 keep_parameter5_4 keep_parameter6_4 keep_vmul_4 keep_vadd_4 keep_vmul_2_4
  refine ⟨s9, ?_, keep_input0_9, keep_vadd_9, keep_vadd_1_9, keep_vmul_2_9, keep_vmul_3_9, keep_vmul_5_9, keep_vmul_6_9, words9⟩
  simpa only [List.append_assoc] using first.concat second


private theorem original_projection_ports_declared :
    originalProjectionPorts.all (fun port => decide (port ∈ regionSizes)) = Bool.true := by decide +kernel

theorem original_chunk0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (mem_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (mem_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (mem_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (mem_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (mem_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (mem_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (mem_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (original0.surfaceBody ++
      (original1.surfaceBody ++
      (original2.surfaceBody ++
      (original3.surfaceBody ++
      (original4.surfaceBody ++
      (original5.surfaceBody ++
      (original6.surfaceBody ++
      (original7.surfaceBody ++
      (original8.surfaceBody ++
      (original9.surfaceBody)))))))))) s t ∧
      MemoryAs t "input0" 131072 (fun a=>bf (tokens a)) ∧
      MemoryAs t "vadd" 256 (fun i => fp one32) ∧
      MemoryAs t "vadd_1" 256 (fun i => fp one32) ∧
      MemoryAs t "vmul_2" 524288 (fun i => fp (FP.mul .ieeeValue (queryHeads i) inverse16)) ∧
      MemoryAs t "vmul_3" 163840 (fun i => fp (FP.mul .ieeeValue (keyProjection i) projectionScale)) ∧
      MemoryAs t "vmul_5" 917504 (fun i => fp (FP.mul .ieeeValue (keyHeads i) inverse16)) ∧
      MemoryAs t "vmul_6" 1048576 (fun i => fp zero32) ∧
      MemoryAs t "vto_copy" 131072 (fun i => bf (if i%512=0 then sixteen16 else plus16)) := by
  have localFit (r : RegionName) (n : Nat) (listed : (r,n) ∈ originalProjectionPorts) : n ≤ b r :=
    fit r n (of_decide_eq_true (List.all_eq_true.mp original_projection_ports_declared (r,n) listed))
  exact original_projection_prefix rest b localFit s mem_input0 mem_parameter0 mem_parameter1 mem_parameter2 mem_parameter3 mem_parameter4 mem_parameter5 mem_parameter6

#axiomsClean original_projection_prefix

#axiomsClean original_chunk0

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
