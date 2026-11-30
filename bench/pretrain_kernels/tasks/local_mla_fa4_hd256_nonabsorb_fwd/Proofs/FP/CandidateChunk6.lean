import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage55
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage56
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage57
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage58
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage59
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage60
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage61
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk6Stage62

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

theorem candidate_chunk6 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_candidate_vto_copy_20 : MemoryAs s "candidate_vto_copy_20" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))))
    (mem_candidate_vto_copy_21 : MemoryAs s "candidate_vto_copy_21" 262144 (fun a=>fp (headLane32 Bool.false (decide (a%256=0)))))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate55.surfaceBody ++
      (candidate56.surfaceBody ++
      (candidate57.surfaceBody ++
      (candidate58.surfaceBody ++
      (candidate59.surfaceBody ++
      (candidate60.surfaceBody ++
      (candidate61.surfaceBody ++
      (candidate62.surfaceBody)))))))) s t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      FirstHeadRows t "candidate_vto_copy_22" 8 (fun j=>bf (weight16 j)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨s55,trace55,keep_candidate_vbmm_1_55,keep_candidate_vcat_2_55,keep_candidate_vcat_3_55,keep_candidate_vto_copy_6_55,words55⟩ :=
    candidate_softmax_stage_55 rest b fit s
      mem_candidate_vbmm_1 mem_candidate_vcat_2 mem_candidate_vcat_3 mem_candidate_vto_copy_20 mem_candidate_vto_copy_21 mem_candidate_vto_copy_6
  obtain ⟨s56,trace56,words56,keep_candidate_vbmm_1_56,keep_candidate_vcat_2_56,keep_candidate_vcat_3_56,keep_candidate_vto_copy_6_56⟩ :=
    candidate_softmax_stage_56 rest b fit s55
      keep_candidate_vbmm_1_55 keep_candidate_vcat_2_55 keep_candidate_vcat_3_55 keep_candidate_vto_copy_6_55 words55
  obtain ⟨s57,trace57,words57,keep_candidate_vbmm_1_57,keep_candidate_vcat_2_57,keep_candidate_vcat_3_57,keep_candidate_vto_copy_6_57,keep_candidate_vmul_19_57⟩ :=
    candidate_softmax_stage_57 rest b fit s56
      words56 keep_candidate_vbmm_1_56 keep_candidate_vcat_2_56 keep_candidate_vcat_3_56 keep_candidate_vto_copy_6_56
  obtain ⟨s58,trace58,words58,keep_candidate_vbmm_1_58,keep_candidate_vcat_2_58,keep_candidate_vcat_3_58,keep_candidate_vto_copy_6_58,keep_candidate_vmul_19_58⟩ :=
    candidate_softmax_stage_58 rest b fit s57
      words57 keep_candidate_vbmm_1_57 keep_candidate_vcat_2_57 keep_candidate_vcat_3_57 keep_candidate_vto_copy_6_57 keep_candidate_vmul_19_57
  obtain ⟨s59,trace59,words59,keep_candidate_vbmm_1_59,keep_candidate_vcat_2_59,keep_candidate_vcat_3_59,keep_candidate_vto_copy_6_59,keep_candidate_vmul_19_59⟩ :=
    candidate_softmax_stage_59 rest b fit s58
      words58 keep_candidate_vbmm_1_58 keep_candidate_vcat_2_58 keep_candidate_vcat_3_58 keep_candidate_vto_copy_6_58 keep_candidate_vmul_19_58
  obtain ⟨s60,trace60,words60,keep_candidate_vbmm_1_60,keep_candidate_vcat_2_60,keep_candidate_vcat_3_60,keep_candidate_vto_copy_6_60⟩ :=
    candidate_softmax_stage_60 rest b fit s59
      words59 keep_candidate_vbmm_1_59 keep_candidate_vcat_2_59 keep_candidate_vcat_3_59 keep_candidate_vto_copy_6_59 keep_candidate_vmul_19_59
  obtain ⟨s61,trace61,words61,keep_candidate_vbmm_1_61,keep_candidate_vcat_2_61,keep_candidate_vcat_3_61,keep_candidate_vto_copy_6_61⟩ :=
    candidate_softmax_stage_61 rest b fit s60
      words60 keep_candidate_vbmm_1_60 keep_candidate_vcat_2_60 keep_candidate_vcat_3_60 keep_candidate_vto_copy_6_60
  obtain ⟨s62,trace62,keep_candidate_vbmm_1_62,keep_candidate_vcat_2_62,keep_candidate_vcat_3_62,words62,keep_candidate_vto_copy_6_62⟩ :=
    candidate_softmax_stage_62 rest b fit s61
      words61 keep_candidate_vbmm_1_61 keep_candidate_vcat_2_61 keep_candidate_vcat_3_61 keep_candidate_vto_copy_6_61
  exact ⟨s62,trace55.concat (trace56.concat (trace57.concat (trace58.concat (trace59.concat (trace60.concat (trace61.concat (trace62))))))),keep_candidate_vbmm_1_62,keep_candidate_vcat_2_62,keep_candidate_vcat_3_62,words62,keep_candidate_vto_copy_6_62⟩
#axiomsClean candidate_chunk6

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
