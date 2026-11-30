import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk0
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk4
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk5
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk7
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk9
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateSource

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open NonAbsorbWideScore (MemoryAs bf fp witnessRest)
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

theorem candidate_run (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (input_input0 : MemoryAs s "input0" 131072 (fun a=>bf (tokens a)))
    (input_parameter0 : MemoryAs s "parameter0" 131072 (fun i=> fp (queryProjection i)))
    (input_parameter1 : MemoryAs s "parameter1" 256 (fun i=> fp zero32))
    (input_parameter2 : MemoryAs s "parameter2" 524288 (fun i=> fp (queryHeads i)))
    (input_parameter3 : MemoryAs s "parameter3" 163840 (fun i=> fp (keyProjection i)))
    (input_parameter4 : MemoryAs s "parameter4" 256 (fun i=> fp zero32))
    (input_parameter5 : MemoryAs s "parameter5" 917504 (fun i=> fp (keyHeads i)))
    (input_parameter6 : MemoryAs s "parameter6" 1048576 (fun i=> fp zero32)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_fwd.Kernels.candidate.surfaceBody s t ∧
      t.mem "out" 0 = bf plus16 := by
  obtain ⟨s0,t0,input_candidate_vadd,input_candidate_vadd_1,input_candidate_vmul_2,input_candidate_vmul_3,input_candidate_vmul_5,input_candidate_vmul_6,input_candidate_vto_copy,input_input0⟩ := candidate_chunk0 rest b fit s input_input0 input_parameter0 input_parameter1 input_parameter2 input_parameter3 input_parameter4 input_parameter5 input_parameter6
  have castFits (r : RegionName) (n : Nat) (present : (r,n) ∈ candidateCastPorts) : n ≤ b r :=
    fit r n (of_decide_eq_true (List.all_eq_true.mp candidate_cast_ports_declared (r,n) present))
  obtain ⟨s1,t1,input_candidate_vto_copy,input_candidate_vto_copy_1,input_candidate_vto_copy_2,input_candidate_vto_copy_3,input_candidate_vto_copy_4,input_candidate_vto_copy_5,input_candidate_vto_copy_6,input_input0⟩ := candidate_chunk1 rest b castFits s0 input_candidate_vadd input_candidate_vadd_1 input_candidate_vmul_2 input_candidate_vmul_3 input_candidate_vmul_5 input_candidate_vmul_6 input_candidate_vto_copy input_input0
  obtain ⟨s2,t2,input_candidate_vmm_1,input_candidate_vto_copy_3,input_candidate_vto_copy_4,input_candidate_vto_copy_5,input_candidate_vto_copy_6,input_input0⟩ := candidate_chunk2 rest b fit s1 input_candidate_vto_copy input_candidate_vto_copy_1 input_candidate_vto_copy_2 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨s3,t3,input_candidate_vmm_1,input_candidate_vmm_2,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk3 rest b fit s2 input_candidate_vmm_1 input_candidate_vto_copy_3 input_candidate_vto_copy_4 input_candidate_vto_copy_5 input_candidate_vto_copy_6 input_input0
  obtain ⟨s4,t4,input_candidate_vcat,input_candidate_vcat_1,input_candidate_vmm_1,input_candidate_vto_copy_19,input_candidate_vto_copy_5,input_candidate_vto_copy_6⟩ := candidate_chunk4 rest b fit s3 input_candidate_vmm_1 input_candidate_vmm_2 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  obtain ⟨s5,t5,input_candidate_vbmm_1,input_candidate_vcat_2,input_candidate_vcat_3,input_candidate_vto_copy_20,input_candidate_vto_copy_21,input_candidate_vto_copy_6⟩ := candidate_chunk5 rest b fit s4 input_candidate_vcat input_candidate_vcat_1 input_candidate_vmm_1 input_candidate_vto_copy_19 input_candidate_vto_copy_5 input_candidate_vto_copy_6
  obtain ⟨s6,t6,input_candidate_vbmm_1,input_candidate_vcat_2,input_candidate_vcat_3,input_candidate_vto_copy_22,input_candidate_vto_copy_6⟩ := candidate_chunk6 rest b fit s5 input_candidate_vbmm_1 input_candidate_vcat_2 input_candidate_vcat_3 input_candidate_vto_copy_20 input_candidate_vto_copy_21 input_candidate_vto_copy_6
  obtain ⟨s7,t7,input_candidate_vbmm_1,input_candidate_vbmm_3,input_candidate_vbmm_4,input_candidate_vto_copy_6⟩ := candidate_chunk7 rest b fit s6 input_candidate_vbmm_1 input_candidate_vcat_2 input_candidate_vcat_3 input_candidate_vto_copy_22 input_candidate_vto_copy_6
  obtain ⟨s8,t8,input_candidate_vbmm_3,input_candidate_vto_copy_6⟩ := candidate_chunk8 rest b fit s7 input_candidate_vbmm_1 input_candidate_vbmm_3 input_candidate_vbmm_4 input_candidate_vto_copy_6
  obtain ⟨s9,t9,input_out⟩ := candidate_chunk9 rest b fit s8 input_candidate_vbmm_3 input_candidate_vto_copy_6
  refine ⟨s9,?_,input_out⟩
  rw [candidate_source]
  simpa only [List.append_assoc] using t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9)))))))))

#axiomsClean candidate_run

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
