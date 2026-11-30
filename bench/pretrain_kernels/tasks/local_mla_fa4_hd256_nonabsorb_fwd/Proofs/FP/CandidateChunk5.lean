import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk5Stage49
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk5Stage50
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk5Stage51
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk5Stage52
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk5Stage53
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk5Stage54

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open NonAbsorbWideScore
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

theorem candidate_chunk5 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vcat : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (mem_candidate_vcat_1 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate49.surfaceBody ++
      (candidate50.surfaceBody ++
      (candidate51.surfaceBody ++
      (candidate52.surfaceBody ++
      (candidate53.surfaceBody ++
      (candidate54.surfaceBody)))))) s t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_20" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_21" 262144 (fun a=>fp (headLane32 Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨s49,trace49,keep_candidate_vcat_49,keep_candidate_vcat_1_49,keep_candidate_vmm_1_49,keep_candidate_vto_copy_19_49,keep_candidate_vto_copy_5_49,keep_candidate_vto_copy_6_49,words49⟩ :=
    candidate_score_stage_49 rest b fit s
      mem_candidate_vcat mem_candidate_vcat_1 mem_candidate_vmm_1 mem_candidate_vto_copy_19 mem_candidate_vto_copy_5 mem_candidate_vto_copy_6
  obtain ⟨s50,trace50,keep_candidate_vcat_50,keep_candidate_vcat_1_50,keep_candidate_vmm_1_50,keep_candidate_vto_copy_6_50,keep_candidate_vbmm_50,words50⟩ :=
    candidate_score_stage_50 rest b fit s49
      keep_candidate_vcat_49 keep_candidate_vcat_1_49 keep_candidate_vmm_1_49 keep_candidate_vto_copy_19_49 keep_candidate_vto_copy_5_49 keep_candidate_vto_copy_6_49 words49
  obtain ⟨s51,trace51,words51,keep_candidate_vcat_1_51,keep_candidate_vto_copy_6_51,keep_candidate_vbmm_51,keep_candidate_vbmm_1_51⟩ :=
    candidate_score_stage_51 rest b fit s50
      keep_candidate_vcat_50 keep_candidate_vcat_1_50 keep_candidate_vmm_1_50 keep_candidate_vto_copy_6_50 keep_candidate_vbmm_50 words50
  obtain ⟨s52,trace52,words52,keep_candidate_vto_copy_6_52,keep_candidate_vbmm_1_52,keep_candidate_vcat_2_52⟩ :=
    candidate_score_stage_52 rest b fit s51
      words51 keep_candidate_vcat_1_51 keep_candidate_vto_copy_6_51 keep_candidate_vbmm_51 keep_candidate_vbmm_1_51
  obtain ⟨s53,trace53,words53,keep_candidate_vto_copy_6_53,keep_candidate_vbmm_1_53,keep_candidate_vcat_2_53,keep_candidate_vcat_3_53⟩ :=
    candidate_score_stage_53 rest b fit s52
      words52 keep_candidate_vto_copy_6_52 keep_candidate_vbmm_1_52 keep_candidate_vcat_2_52
  obtain ⟨s54,trace54,keep_candidate_vbmm_1_54,keep_candidate_vcat_2_54,keep_candidate_vcat_3_54,keep_candidate_vto_copy_20_54,words54,keep_candidate_vto_copy_6_54⟩ :=
    candidate_score_stage_54 rest b fit s53
      words53 keep_candidate_vto_copy_6_53 keep_candidate_vbmm_1_53 keep_candidate_vcat_2_53 keep_candidate_vcat_3_53
  exact ⟨s54,trace49.concat (trace50.concat (trace51.concat (trace52.concat (trace53.concat (trace54))))),keep_candidate_vbmm_1_54,keep_candidate_vcat_2_54,keep_candidate_vcat_3_54,keep_candidate_vto_copy_20_54,words54,keep_candidate_vto_copy_6_54⟩
#axiomsClean candidate_chunk5

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
