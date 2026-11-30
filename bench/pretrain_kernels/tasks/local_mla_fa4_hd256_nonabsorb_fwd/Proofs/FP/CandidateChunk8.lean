import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage67
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage68
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage69
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage70
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage71
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage72
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage73
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.CandidateChunk8Stage74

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

theorem candidate_chunk8 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (mem_candidate_vbmm_3 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp scoreWord))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate67.surfaceBody ++
      (candidate68.surfaceBody ++
      (candidate69.surfaceBody ++
      (candidate70.surfaceBody ++
      (candidate71.surfaceBody ++
      (candidate72.surfaceBody ++
      (candidate73.surfaceBody ++
      (candidate74.surfaceBody)))))))) s t ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨s67,trace67,words67,keep_candidate_vbmm_1_67,keep_candidate_vbmm_3_67,keep_candidate_vto_copy_6_67⟩ :=
    candidate_softmax_stage_67 rest b fit s
      mem_candidate_vbmm_1 mem_candidate_vbmm_3 mem_candidate_vbmm_4 mem_candidate_vto_copy_6
  obtain ⟨s68,trace68,words68,keep_candidate_vbmm_1_68,keep_candidate_vbmm_3_68,keep_candidate_vto_copy_6_68,keep_candidate_vmul_20_68⟩ :=
    candidate_softmax_stage_68 rest b fit s67
      words67 keep_candidate_vbmm_1_67 keep_candidate_vbmm_3_67 keep_candidate_vto_copy_6_67
  obtain ⟨s69,trace69,words69,keep_candidate_vbmm_1_69,keep_candidate_vbmm_3_69,keep_candidate_vto_copy_6_69,keep_candidate_vmul_20_69⟩ :=
    candidate_softmax_stage_69 rest b fit s68
      words68 keep_candidate_vbmm_1_68 keep_candidate_vbmm_3_68 keep_candidate_vto_copy_6_68 keep_candidate_vmul_20_68
  obtain ⟨s70,trace70,words70,keep_candidate_vbmm_1_70,keep_candidate_vbmm_3_70,keep_candidate_vto_copy_6_70,keep_candidate_vmul_20_70⟩ :=
    candidate_softmax_stage_70 rest b fit s69
      words69 keep_candidate_vbmm_1_69 keep_candidate_vbmm_3_69 keep_candidate_vto_copy_6_69 keep_candidate_vmul_20_69
  obtain ⟨s71,trace71,words71,keep_candidate_vbmm_1_71,keep_candidate_vbmm_3_71,keep_candidate_vto_copy_6_71⟩ :=
    candidate_softmax_stage_71 rest b fit s70
      words70 keep_candidate_vbmm_1_70 keep_candidate_vbmm_3_70 keep_candidate_vto_copy_6_70 keep_candidate_vmul_20_70
  obtain ⟨s72,trace72,words72,keep_candidate_vbmm_1_72,keep_candidate_vbmm_3_72,keep_candidate_vto_copy_6_72⟩ :=
    candidate_softmax_stage_72 rest b fit s71
      words71 keep_candidate_vbmm_1_71 keep_candidate_vbmm_3_71 keep_candidate_vto_copy_6_71
  obtain ⟨s73,trace73,words73,keep_candidate_vbmm_1_73,keep_candidate_vbmm_3_73,keep_candidate_vto_copy_6_73⟩ :=
    candidate_softmax_stage_73 rest b fit s72
      words72 keep_candidate_vbmm_1_72 keep_candidate_vbmm_3_72 keep_candidate_vto_copy_6_72
  obtain ⟨s74,trace74,keep_candidate_vbmm_3_74,keep_candidate_vto_copy_6_74⟩ :=
    candidate_softmax_stage_74 rest b fit s73
      words73 keep_candidate_vbmm_1_73 keep_candidate_vbmm_3_73 keep_candidate_vto_copy_6_73
  exact ⟨s74,trace67.concat (trace68.concat (trace69.concat (trace70.concat (trace71.concat (trace72.concat (trace73.concat (trace74))))))),keep_candidate_vbmm_3_74,keep_candidate_vto_copy_6_74⟩
#axiomsClean candidate_chunk8

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
