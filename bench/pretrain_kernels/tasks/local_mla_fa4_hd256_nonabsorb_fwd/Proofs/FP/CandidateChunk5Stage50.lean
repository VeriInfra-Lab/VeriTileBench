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

theorem candidate_score_stage_50 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (keep_candidate_vcat_49 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keep_candidate_vcat_1_49 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (keep_candidate_vmm_1_49 : MemoryAs s "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vto_copy_19_49 : MemoryAs s "candidate_vto_copy_19" 65536 (fun _ => bf one16))
    (keep_candidate_vto_copy_5_49 : MemoryAs s "candidate_vto_copy_5" 917504 (fun i => bf (if i/256%448=0 ∧ i%256=0 then keyWord else plus16)))
    (keep_candidate_vto_copy_6_49 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (words49 : MemoryAs s "candidate_vbmm" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0))))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate50.surfaceBody s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vbmm" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s50, trace50, frame50, words50⟩ := executeWordsCandidate50 stageModel b s keep_candidate_vto_copy_19_49 keep_candidate_vto_copy_5_49 (fit "candidate_vto_copy_19" 65536 (by decide)) (fit "candidate_vto_copy_5" 917504 (by decide)) (fit "candidate_vbmm_1" 524288 (by decide))
  have keep_candidate_vcat_50 : MemoryAs s50 "candidate_vcat" 131072 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_candidate_vcat_49
  have keep_candidate_vcat_1_50 : MemoryAs s50 "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    memory_preserve frame50 (by decide) keep_candidate_vcat_1_49
  have keep_candidate_vmm_1_50 : MemoryAs s50 "candidate_vmm_1" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame50 (by decide) keep_candidate_vmm_1_49
  have keep_candidate_vto_copy_6_50 : MemoryAs s50 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame50 (by decide) keep_candidate_vto_copy_6_49
  have keep_candidate_vbmm_50 : MemoryAs s50 "candidate_vbmm" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))) :=
    memory_preserve frame50 (by decide) words49
  exact ⟨s50,trace50,keep_candidate_vcat_50,keep_candidate_vcat_1_50,keep_candidate_vmm_1_50,keep_candidate_vto_copy_6_50,keep_candidate_vbmm_50,words50⟩

#axiomsClean candidate_score_stage_50

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
