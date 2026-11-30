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

attribute [local irreducible] runCandidate61 in
private theorem candidate_softmax_stage_61_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (hasAll : 131072 ≤ rows) (s : State Word)
    (words60 : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a=>fp (newCausalHDWord a)))
    (keep_candidate_vbmm_1_60 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_60 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_60 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_60 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate61 rows).surfaceBody s t ∧
      FirstHeadRows t "candidate_vsoftmax" 8 (fun j=>fp (firstProbability j)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack61 := runCandidate61 primitive rows s
  let s61 := pack61.val
  have trace61 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate61 rows).surfaceBody s s61 :=
    ⟨pack61.property, safeCandidate61 primitive rows s b (fit "candidate_vmasked_fill_2" 131072 (by decide)) fits (fits.trans (fit "candidate_vsoftmax" 131072 (by decide)))⟩
  have frame61 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vsoftmax" ∨ rows≤off → s61.mem x off=s.mem x off :=
    frameCandidate61 primitive rows s
  have words61 : FirstHeadRows s61 "candidate_vsoftmax" 8 (fun j=>fp (firstProbability j)) := by
    intro g j
    have group := g.isLt
    have lane := j.isLt
    exact stageWordsCandidate61 (projectionRest rest) rows s words60 g j (by omega)
  have keep_candidate_vbmm_1_61 : MemoryAs s61 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame61 (by decide) keep_candidate_vbmm_1_60
  have keep_candidate_vcat_2_61 : MemoryAs s61 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame61 (by decide) keep_candidate_vcat_2_60
  have keep_candidate_vcat_3_61 : MemoryAs s61 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame61 (by decide) keep_candidate_vcat_3_60
  have keep_candidate_vto_copy_6_61 : MemoryAs s61 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame61 (by decide) keep_candidate_vto_copy_6_60
  exact ⟨s61,trace61,words61,keep_candidate_vbmm_1_61,keep_candidate_vcat_2_61,keep_candidate_vcat_3_61,keep_candidate_vto_copy_6_61⟩

theorem candidate_softmax_stage_61 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words60 : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a=>fp (newCausalHDWord a)))
    (keep_candidate_vbmm_1_60 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_60 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_60 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_60 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate61.surfaceBody s t ∧
      FirstHeadRows t "candidate_vsoftmax" 8 (fun j=>fp (firstProbability j)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, words61, keep_candidate_vbmm_1_61, keep_candidate_vcat_2_61, keep_candidate_vcat_3_61, keep_candidate_vto_copy_6_61⟩ :=
    candidate_softmax_stage_61_at rest b fit 131072 (Nat.le_refl _) (Nat.le_refl _) s
      words60 keep_candidate_vbmm_1_60 keep_candidate_vcat_2_60 keep_candidate_vcat_3_60 keep_candidate_vto_copy_6_60
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate61_exact).trans candidate61_shared.symm) trace, words61, keep_candidate_vbmm_1_61, keep_candidate_vcat_2_61, keep_candidate_vcat_3_61, keep_candidate_vto_copy_6_61⟩


#axiomsClean candidate_softmax_stage_61

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
