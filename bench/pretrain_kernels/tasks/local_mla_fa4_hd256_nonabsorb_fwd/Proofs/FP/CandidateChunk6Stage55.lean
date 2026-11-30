import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate55ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate58ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate59ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate60ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate61SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate62OutputCopy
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

theorem candidate_softmax_stage_55 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_candidate_vto_copy_20 : MemoryAs s "candidate_vto_copy_20" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))))
    (mem_candidate_vto_copy_21 : MemoryAs s "candidate_vto_copy_21" 262144 (fun a=>fp (headLane32 Bool.false (decide (a%256=0)))))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate55.surfaceBody s t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vbmm_2" 131072 (fun _ => fp scoreWord) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s55, trace55, frame55, words55⟩ := runScoreCandidate55 stageModel b s mem_candidate_vto_copy_20 mem_candidate_vto_copy_21 (fit "candidate_vto_copy_20" 262144 (by decide)) (fit "candidate_vto_copy_21" 262144 (by decide)) (fit "candidate_vbmm_2" 131072 (by decide))
  have keep_candidate_vbmm_1_55 : MemoryAs s55 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame55 (by decide) mem_candidate_vbmm_1
  have keep_candidate_vcat_2_55 : MemoryAs s55 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame55 (by decide) mem_candidate_vcat_2
  have keep_candidate_vcat_3_55 : MemoryAs s55 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame55 (by decide) mem_candidate_vcat_3
  have keep_candidate_vto_copy_6_55 : MemoryAs s55 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame55 (by decide) mem_candidate_vto_copy_6
  exact ⟨s55,trace55,keep_candidate_vbmm_1_55,keep_candidate_vcat_2_55,keep_candidate_vcat_3_55,keep_candidate_vto_copy_6_55,words55⟩

#axiomsClean candidate_softmax_stage_55

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
