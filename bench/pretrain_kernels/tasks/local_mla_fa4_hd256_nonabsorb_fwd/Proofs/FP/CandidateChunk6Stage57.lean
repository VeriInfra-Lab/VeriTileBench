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

attribute [local irreducible] runCandidate57 in
private theorem candidate_softmax_stage_57_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 128) (s : State Word)
    (words56 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore))
    (keep_candidate_vbmm_1_56 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_56 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_56 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_56 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate57 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vadd_6" rows (fun a=>signed ((a : Int)+128)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack57 := runCandidate57 primitive rows s
  let s57 := pack57.val
  have trace57 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate57 rows).surfaceBody s s57 :=
    ⟨pack57.property, safeCandidate57 primitive rows s b fits (fits.trans (fit "candidate_vadd_6" 128 (by decide)))⟩
  have frame57 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd_6" ∨ rows≤off → s57.mem x off=s.mem x off :=
    frameCandidate57 primitive rows s
  have words57 : MemoryAs s57 "candidate_vadd_6" rows (fun a=>signed ((a : Int)+128)) := stageWordsCandidate57 primitive rows s fits
  have keep_candidate_vbmm_1_57 : MemoryAs s57 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame57 (by decide) keep_candidate_vbmm_1_56
  have keep_candidate_vcat_2_57 : MemoryAs s57 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame57 (by decide) keep_candidate_vcat_2_56
  have keep_candidate_vcat_3_57 : MemoryAs s57 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame57 (by decide) keep_candidate_vcat_3_56
  have keep_candidate_vto_copy_6_57 : MemoryAs s57 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame57 (by decide) keep_candidate_vto_copy_6_56
  have keep_candidate_vmul_19_57 : MemoryAs s57 "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) :=
    memory_preserve frame57 (by decide) words56
  exact ⟨s57,trace57,words57,keep_candidate_vbmm_1_57,keep_candidate_vcat_2_57,keep_candidate_vcat_3_57,keep_candidate_vto_copy_6_57,keep_candidate_vmul_19_57⟩

theorem candidate_softmax_stage_57 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words56 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore))
    (keep_candidate_vbmm_1_56 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_56 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_56 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_56 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate57.surfaceBody s t ∧
      MemoryAs t "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) := by
  obtain ⟨t, trace, words57, keep_candidate_vbmm_1_57, keep_candidate_vcat_2_57, keep_candidate_vcat_3_57, keep_candidate_vto_copy_6_57, keep_candidate_vmul_19_57⟩ :=
    candidate_softmax_stage_57_at rest b fit 128 (Nat.le_refl _) s
      words56 keep_candidate_vbmm_1_56 keep_candidate_vcat_2_56 keep_candidate_vcat_3_56 keep_candidate_vto_copy_6_56
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate57_exact).trans candidate57_shared.symm) trace, words57, keep_candidate_vbmm_1_57, keep_candidate_vcat_2_57, keep_candidate_vcat_3_57, keep_candidate_vto_copy_6_57, keep_candidate_vmul_19_57⟩


#axiomsClean candidate_softmax_stage_57

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
