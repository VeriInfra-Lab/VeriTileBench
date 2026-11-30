import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate67ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate68ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate69ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate70ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate71ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate72SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate73OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate74OutputStep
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

theorem candidate_softmax_stage_74 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words73 : FirstHeadRows s "candidate_vto_copy_25" 8 (fun j=>bf (weight16 j)))
    (keep_candidate_vbmm_1_73 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_73 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_73 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate74.surfaceBody s t ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s74, trace74, frame74, words74⟩ := runOutputCandidate74 stageModel b s words73 keep_candidate_vbmm_1_73 (fit "candidate_vto_copy_25" 131072 (by decide)) (fit "candidate_vbmm_1" 524288 (by decide)) (fit "candidate_vbmm_5" 262144 (by decide))
  have keep_candidate_vbmm_3_74 : WideFirstHeadRows s74 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame74 (by decide) keep_candidate_vbmm_3_73
  have keep_candidate_vto_copy_6_74 : MemoryAs s74 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame74 (by decide) keep_candidate_vto_copy_6_73
  exact ⟨s74,trace74,keep_candidate_vbmm_3_74,keep_candidate_vto_copy_6_74⟩

#axiomsClean candidate_softmax_stage_74

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
