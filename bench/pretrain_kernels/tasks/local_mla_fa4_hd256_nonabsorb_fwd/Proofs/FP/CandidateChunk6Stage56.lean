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

private theorem trace_at_source {M : Algebra Word} {b : RegionName → Nat}
    {code pinned : List ComputeStmt} {s t : State Word}
    (same : code = pinned) (ran : Trace M b code s t) :
    Trace M b pinned s t := same ▸ ran

attribute [local irreducible] runCandidate56 in
private theorem candidate_softmax_stage_56_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (s : State Word)
    (keep_candidate_vbmm_1_55 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_55 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_55 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_55 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (words55 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (widthCandidate56 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vmul_19" rows (fun a=>fp scaledHDScore) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack56 := runCandidate56 stageModel rows s
  let s56 := pack56.val
  have trace56 : Trace (model primitive) b (widthCandidate56 rows).surfaceBody s s56 :=
    ⟨pack56.property, safeCandidate56 stageModel rows s b (fit "candidate_vbmm_2" 131072 (by decide)) fits (fits.trans (fit "candidate_vmul_19" 131072 (by decide)))⟩
  have frame56 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_19" ∨ rows≤off → s56.mem x off=s.mem x off :=
    frameCandidate56 stageModel rows s
  have words56 : MemoryAs s56 "candidate_vmul_19" rows (fun a=>fp scaledHDScore) := stageWordsCandidate56 stageModel rows s fits words55
  have keep_candidate_vbmm_1_56 : MemoryAs s56 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame56 (by decide) keep_candidate_vbmm_1_55
  have keep_candidate_vcat_2_56 : MemoryAs s56 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame56 (by decide) keep_candidate_vcat_2_55
  have keep_candidate_vcat_3_56 : MemoryAs s56 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame56 (by decide) keep_candidate_vcat_3_55
  have keep_candidate_vto_copy_6_56 : MemoryAs s56 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame56 (by decide) keep_candidate_vto_copy_6_55
  exact ⟨s56,trace56,words56,keep_candidate_vbmm_1_56,keep_candidate_vcat_2_56,keep_candidate_vcat_3_56,keep_candidate_vto_copy_6_56⟩

theorem candidate_softmax_stage_56 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (keep_candidate_vbmm_1_55 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_55 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_55 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_55 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (words55 : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate56.surfaceBody s t ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, words56, keep_candidate_vbmm_1_56, keep_candidate_vcat_2_56, keep_candidate_vcat_3_56, keep_candidate_vto_copy_6_56⟩ :=
    candidate_softmax_stage_56_at rest b fit 131072 (Nat.le_refl _) s
      keep_candidate_vbmm_1_55 keep_candidate_vcat_2_55 keep_candidate_vcat_3_55 keep_candidate_vto_copy_6_55 words55
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody widthCandidate56_exact)) trace, words56, keep_candidate_vbmm_1_56, keep_candidate_vcat_2_56, keep_candidate_vcat_3_56, keep_candidate_vto_copy_6_56⟩


#axiomsClean candidate_softmax_stage_56

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
