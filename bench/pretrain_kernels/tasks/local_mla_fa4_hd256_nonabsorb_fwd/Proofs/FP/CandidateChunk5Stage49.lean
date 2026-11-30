import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.HeadConcatValues
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate49MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate50MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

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

theorem candidate_score_stage_49 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vcat : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (mem_candidate_vcat_1 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (mem_candidate_vmm_1 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vto_copy_19 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (mem_candidate_vto_copy_5 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate49.surfaceBody s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_19" 65536 (fun _ => bf one16) ∧
      MemoryAs t "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vbmm" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s49, trace49, frame49, words49⟩ := executeWordsCandidate49 stageModel b s mem_candidate_vto_copy_19 mem_candidate_vto_copy_5 (fit "candidate_vto_copy_19" 65536 (by decide)) (fit "candidate_vto_copy_5" 917504 (by decide)) (fit "candidate_vbmm" 393216 (by decide))
  have keep_candidate_vcat_49 : MemoryAs s49 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) mem_candidate_vcat
  have keep_candidate_vcat_1_49 : MemoryAs s49 "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame49 (by decide) mem_candidate_vcat_1
  have keep_candidate_vmm_1_49 : MemoryAs s49 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame49 (by decide) mem_candidate_vmm_1
  have keep_candidate_vto_copy_19_49 : MemoryAs s49 "candidate_vto_copy_19" 65536 (fun _ => bf one16) :=
    memory_preserve frame49 (by decide) mem_candidate_vto_copy_19
  have keep_candidate_vto_copy_5_49 : MemoryAs s49 "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)) :=
    memory_preserve frame49 (by decide) mem_candidate_vto_copy_5
  have keep_candidate_vto_copy_6_49 : MemoryAs s49 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame49 (by decide) mem_candidate_vto_copy_6
  exact ⟨s49,trace49,keep_candidate_vcat_49,keep_candidate_vcat_1_49,keep_candidate_vmm_1_49,keep_candidate_vto_copy_19_49,keep_candidate_vto_copy_5_49,keep_candidate_vto_copy_6_49,words49⟩

#axiomsClean candidate_score_stage_49

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
