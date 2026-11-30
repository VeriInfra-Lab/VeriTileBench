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

attribute [local irreducible] runCandidate58 in
private theorem candidate_softmax_stage_58_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 128) (s : State Word)
    (words57 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128)))
    (keep_candidate_vbmm_1_57 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_57 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_57 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_57 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_19_57 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate58 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vsub_2" rows (fun a=>signed (a : Int)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack58 := runCandidate58 primitive rows s
  let s58 := pack58.val
  have trace58 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate58 rows).surfaceBody s s58 :=
    ⟨pack58.property, safeCandidate58 primitive rows s b (fit "candidate_vadd_6" 128 (by decide)) fits (fits.trans (fit "candidate_vsub_2" 128 (by decide)))⟩
  have frame58 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vsub_2" ∨ rows≤off → s58.mem x off=s.mem x off :=
    frameCandidate58 primitive rows s
  have words58 : MemoryAs s58 "candidate_vsub_2" rows (fun a=>signed (a : Int)) := stageWordsCandidate58 primitive rows s fits words57
  have keep_candidate_vbmm_1_58 : MemoryAs s58 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame58 (by decide) keep_candidate_vbmm_1_57
  have keep_candidate_vcat_2_58 : MemoryAs s58 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame58 (by decide) keep_candidate_vcat_2_57
  have keep_candidate_vcat_3_58 : MemoryAs s58 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame58 (by decide) keep_candidate_vcat_3_57
  have keep_candidate_vto_copy_6_58 : MemoryAs s58 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame58 (by decide) keep_candidate_vto_copy_6_57
  have keep_candidate_vmul_19_58 : MemoryAs s58 "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) :=
    memory_preserve frame58 (by decide) keep_candidate_vmul_19_57
  exact ⟨s58,trace58,words58,keep_candidate_vbmm_1_58,keep_candidate_vcat_2_58,keep_candidate_vcat_3_58,keep_candidate_vto_copy_6_58,keep_candidate_vmul_19_58⟩

theorem candidate_softmax_stage_58 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words57 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128)))
    (keep_candidate_vbmm_1_57 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_57 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_3_57 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_57 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_19_57 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate58.surfaceBody s t ∧
      MemoryAs t "candidate_vsub_2" 128 (fun a=>signed (a : Int)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledHDScore) := by
  obtain ⟨t, trace, words58, keep_candidate_vbmm_1_58, keep_candidate_vcat_2_58, keep_candidate_vcat_3_58, keep_candidate_vto_copy_6_58, keep_candidate_vmul_19_58⟩ :=
    candidate_softmax_stage_58_at rest b fit 128 (Nat.le_refl _) s
      words57 keep_candidate_vbmm_1_57 keep_candidate_vcat_2_57 keep_candidate_vcat_3_57 keep_candidate_vto_copy_6_57 keep_candidate_vmul_19_57
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate58_exact).trans candidate58_shared.symm) trace, words58, keep_candidate_vbmm_1_58, keep_candidate_vcat_2_58, keep_candidate_vcat_3_58, keep_candidate_vto_copy_6_58, keep_candidate_vmul_19_58⟩


#axiomsClean candidate_softmax_stage_58

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
