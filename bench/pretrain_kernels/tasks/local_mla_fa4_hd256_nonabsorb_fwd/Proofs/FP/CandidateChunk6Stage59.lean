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

attribute [local irreducible] runCandidate59 in
private theorem candidate_softmax_stage_59_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 16384) (s : State Word)
    (words58 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int)))
    (keep_candidate_vbmm_1_58 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_58 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_58 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_58 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_19_58 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate59 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vgt" rows (fun a=>predicate (causalOff a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack59 := runCandidate59 primitive rows s
  let s59 := pack59.val
  have trace59 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate59 rows).surfaceBody s s59 :=
    ⟨pack59.property, safeCandidate59 primitive rows s b (fit "candidate_vsub_2" 128 (by decide)) fits (fits.trans (fit "candidate_vgt" 16384 (by decide)))⟩
  have frame59 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vgt" ∨ rows≤off → s59.mem x off=s.mem x off :=
    frameCandidate59 primitive rows s
  have words59 : MemoryAs s59 "candidate_vgt" rows (fun a=>predicate (causalOff a)) := stageWordsCandidate59 primitive rows s fits words58
  have keep_candidate_vbmm_1_59 : MemoryAs s59 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame59 (by decide) keep_candidate_vbmm_1_58
  have keep_candidate_vcat_2_59 : MemoryAs s59 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame59 (by decide) keep_candidate_vcat_2_58
  have keep_candidate_vcat_3_59 : MemoryAs s59 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame59 (by decide) keep_candidate_vcat_3_58
  have keep_candidate_vto_copy_6_59 : MemoryAs s59 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame59 (by decide) keep_candidate_vto_copy_6_58
  have keep_candidate_vmul_19_59 : MemoryAs s59 "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) :=
    memory_preserve frame59 (by decide) keep_candidate_vmul_19_58
  exact ⟨s59,trace59,words59,keep_candidate_vbmm_1_59,keep_candidate_vcat_2_59,keep_candidate_vcat_3_59,keep_candidate_vto_copy_6_59,keep_candidate_vmul_19_59⟩

theorem candidate_softmax_stage_59 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words58 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int)))
    (keep_candidate_vbmm_1_58 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_58 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_58 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_58 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_19_58 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate59.surfaceBody s t ∧
      MemoryAs t "candidate_vgt" 16384 (fun a=>predicate (causalOff a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) := by
  obtain ⟨t, trace, words59, keep_candidate_vbmm_1_59, keep_candidate_vcat_2_59, keep_candidate_vcat_3_59, keep_candidate_vto_copy_6_59, keep_candidate_vmul_19_59⟩ :=
    candidate_softmax_stage_59_at rest b fit 16384 (Nat.le_refl _) s
      words58 keep_candidate_vbmm_1_58 keep_candidate_vcat_2_58 keep_candidate_vcat_3_58 keep_candidate_vto_copy_6_58 keep_candidate_vmul_19_58
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate59_exact).trans candidate59_shared.symm) trace, words59, keep_candidate_vbmm_1_59, keep_candidate_vcat_2_59, keep_candidate_vcat_3_59, keep_candidate_vto_copy_6_59, keep_candidate_vmul_19_59⟩


#axiomsClean candidate_softmax_stage_59

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
