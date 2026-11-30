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

private theorem trace_at_source {M : Algebra Word} {b : RegionName → Nat}
    {code pinned : List ComputeStmt} {s t : State Word}
    (same : code = pinned) (ran : Trace M b code s t) :
    Trace M b pinned s t := same ▸ ran

attribute [local irreducible] runCandidate52 in
private theorem candidate_score_stage_52_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 524288) (s : State Word)
    (words51 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_1_51 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (keep_candidate_vto_copy_6_51 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vbmm_51 : MemoryAs s "candidate_vbmm" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))))
    (keep_candidate_vbmm_1_51 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (widthCandidate52 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vcat_3" rows (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack52 := runCandidate52 stageModel rows s
  let s52 := pack52.val
  have trace52 : Trace (model primitive) b (widthCandidate52 rows).surfaceBody s s52 :=
    ⟨pack52.property, safeCandidate52 stageModel rows s b (fit "candidate_vbmm" 393216 (by decide)) (fit "candidate_vcat_1" 16384 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vcat_3" 524288 (by decide)))⟩
  have frame52 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vcat_3" ∨ rows≤off → s52.mem x off=s.mem x off :=
    frameCandidate52 stageModel rows s
  have words52 : MemoryAs s52 "candidate_vcat_3" rows (fun a=>bf (headLane Bool.false (decide (a%256=0)))) := stageWordsCandidate52 stageModel rows s keep_candidate_vbmm_51 keep_candidate_vcat_1_51
  have keep_candidate_vto_copy_6_52 : MemoryAs s52 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame52 (by decide) keep_candidate_vto_copy_6_51
  have keep_candidate_vbmm_1_52 : MemoryAs s52 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame52 (by decide) keep_candidate_vbmm_1_51
  have keep_candidate_vcat_2_52 : MemoryAs s52 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame52 (by decide) words51
  exact ⟨s52,trace52,words52,keep_candidate_vto_copy_6_52,keep_candidate_vbmm_1_52,keep_candidate_vcat_2_52⟩

theorem candidate_score_stage_52 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words51 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (keep_candidate_vcat_1_51 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (keep_candidate_vto_copy_6_51 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vbmm_51 : MemoryAs s "candidate_vbmm" 393216 (fun a=>bf (headLane Bool.false (decide (a%192=0)))))
    (keep_candidate_vbmm_1_51 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate52.surfaceBody s t ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) := by
  obtain ⟨t,ran,words52,keep_candidate_vto_copy_6_52,keep_candidate_vbmm_1_52,keep_candidate_vcat_2_52⟩ :=
    candidate_score_stage_52_at rest b fit 524288 (Nat.le_refl _) s
      words51 keep_candidate_vcat_1_51 keep_candidate_vto_copy_6_51 keep_candidate_vbmm_51 keep_candidate_vbmm_1_51
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody widthCandidate52_exact)) ran,words52,keep_candidate_vto_copy_6_52,keep_candidate_vbmm_1_52,keep_candidate_vcat_2_52⟩

#axiomsClean candidate_score_stage_52

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
