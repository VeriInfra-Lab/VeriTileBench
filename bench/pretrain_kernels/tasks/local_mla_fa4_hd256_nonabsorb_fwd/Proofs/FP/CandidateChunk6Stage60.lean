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

attribute [local irreducible] runCandidate60 in
private theorem candidate_softmax_stage_60_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (s : State Word)
    (words59 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vbmm_1_59 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_59 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_59 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_59 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_19_59 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate60 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vmasked_fill_2" rows (fun a=>fp (newCausalHDWord a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack60 := runCandidate60 primitive rows s
  let s60 := pack60.val
  have trace60 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate60 rows).surfaceBody s s60 :=
    ⟨pack60.property, safeCandidate60 primitive rows s b (fit "candidate_vgt" 16384 (by decide)) (fit "candidate_vmul_19" 131072 (by decide)) fits (fits.trans (fit "candidate_vmasked_fill_2" 131072 (by decide)))⟩
  have frame60 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmasked_fill_2" ∨ rows≤off → s60.mem x off=s.mem x off :=
    frameCandidate60 primitive rows s
  have words60 : MemoryAs s60 "candidate_vmasked_fill_2" rows (fun a=>fp (newCausalHDWord a)) := stageWordsCandidate60 primitive rows s fits words59 keep_candidate_vmul_19_59
  have keep_candidate_vbmm_1_60 : MemoryAs s60 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame60 (by decide) keep_candidate_vbmm_1_59
  have keep_candidate_vcat_2_60 : MemoryAs s60 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame60 (by decide) keep_candidate_vcat_2_59
  have keep_candidate_vcat_3_60 : MemoryAs s60 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame60 (by decide) keep_candidate_vcat_3_59
  have keep_candidate_vto_copy_6_60 : MemoryAs s60 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame60 (by decide) keep_candidate_vto_copy_6_59
  exact ⟨s60,trace60,words60,keep_candidate_vbmm_1_60,keep_candidate_vcat_2_60,keep_candidate_vcat_3_60,keep_candidate_vto_copy_6_60⟩

theorem candidate_softmax_stage_60 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words59 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vbmm_1_59 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_59 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_59 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_59 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_19_59 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate60.surfaceBody s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a=>fp (newCausalHDWord a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, words60, keep_candidate_vbmm_1_60, keep_candidate_vcat_2_60, keep_candidate_vcat_3_60, keep_candidate_vto_copy_6_60⟩ :=
    candidate_softmax_stage_60_at rest b fit 131072 (Nat.le_refl _) s
      words59 keep_candidate_vbmm_1_59 keep_candidate_vcat_2_59 keep_candidate_vcat_3_59 keep_candidate_vto_copy_6_59 keep_candidate_vmul_19_59
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate60_exact).trans candidate60_shared.symm) trace, words60, keep_candidate_vbmm_1_60, keep_candidate_vcat_2_60, keep_candidate_vcat_3_60, keep_candidate_vto_copy_6_60⟩


#axiomsClean candidate_softmax_stage_60

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
