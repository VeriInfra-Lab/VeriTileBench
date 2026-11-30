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

attribute [local irreducible] runCandidate62 in
private theorem candidate_softmax_stage_62_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (hasAll : 131072 ≤ rows) (s : State Word)
    (words61 : FirstHeadRows s "candidate_vsoftmax" 8 (fun j=>fp (firstProbability j)))
    (keep_candidate_vbmm_1_61 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_61 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_61 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_61 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate62 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      FirstHeadRows t "candidate_vto_copy_22" 8 (fun j=>bf (weight16 j)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack62 := runCandidate62 primitive rows s
  let s62 := pack62.val
  have trace62 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate62 rows).surfaceBody s s62 :=
    ⟨pack62.property, safeCandidate62 primitive rows s b (fit "candidate_vsoftmax" 131072 (by decide)) fits (fits.trans (fit "candidate_vto_copy_22" 131072 (by decide)))⟩
  have frame62 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_22" ∨ rows≤off → s62.mem x off=s.mem x off :=
    frameCandidate62 primitive rows s
  have words62 : FirstHeadRows s62 "candidate_vto_copy_22" 8 (fun j=>bf (weight16 j)) := stageWordsCandidate62 primitive rows s hasAll words61
  have keep_candidate_vbmm_1_62 : MemoryAs s62 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame62 (by decide) keep_candidate_vbmm_1_61
  have keep_candidate_vcat_2_62 : MemoryAs s62 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame62 (by decide) keep_candidate_vcat_2_61
  have keep_candidate_vcat_3_62 : MemoryAs s62 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame62 (by decide) keep_candidate_vcat_3_61
  have keep_candidate_vto_copy_6_62 : MemoryAs s62 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame62 (by decide) keep_candidate_vto_copy_6_61
  exact ⟨s62,trace62,keep_candidate_vbmm_1_62,keep_candidate_vcat_2_62,keep_candidate_vcat_3_62,words62,keep_candidate_vto_copy_6_62⟩

theorem candidate_softmax_stage_62 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words61 : FirstHeadRows s "candidate_vsoftmax" 8 (fun j=>fp (firstProbability j)))
    (keep_candidate_vbmm_1_61 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_61 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_61 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_61 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate62.surfaceBody s t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      FirstHeadRows t "candidate_vto_copy_22" 8 (fun j=>bf (weight16 j)) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, keep_candidate_vbmm_1_62, keep_candidate_vcat_2_62, keep_candidate_vcat_3_62, words62, keep_candidate_vto_copy_6_62⟩ :=
    candidate_softmax_stage_62_at rest b fit 131072 (Nat.le_refl _) (Nat.le_refl _) s
      words61 keep_candidate_vbmm_1_61 keep_candidate_vcat_2_61 keep_candidate_vcat_3_61 keep_candidate_vto_copy_6_61
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate62_exact).trans candidate62_shared.symm) trace, keep_candidate_vbmm_1_62, keep_candidate_vcat_2_62, keep_candidate_vcat_3_62, words62, keep_candidate_vto_copy_6_62⟩


#axiomsClean candidate_softmax_stage_62

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
