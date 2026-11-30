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

attribute [local irreducible] runCandidate53 in
private theorem candidate_score_stage_53_at (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (rows : Nat) (rowsFit : rows ≤ 262144) (s : State Word)
    (words52 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_52 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vbmm_1_52 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_52 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0))))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (widthCandidate53 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_20" rows (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack53 := runCandidate53 stageModel rows s
  let s53 := pack53.val
  have trace53 : Trace (model primitive) b (widthCandidate53 rows).surfaceBody s s53 :=
    ⟨pack53.property, safeCandidate53 stageModel rows s b (fit "candidate_vcat_2" 524288 (by decide)) rowsFit (rowsFit.trans (fit "candidate_vto_copy_20" 262144 (by decide)))⟩
  have frame53 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_20" ∨ rows≤off → s53.mem x off=s.mem x off :=
    frameCandidate53 stageModel rows s
  have words53 : MemoryAs s53 "candidate_vto_copy_20" rows (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))) := stageWordsCandidate53 stageModel rows s keep_candidate_vcat_2_52
  have keep_candidate_vto_copy_6_53 : MemoryAs s53 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame53 (by decide) keep_candidate_vto_copy_6_52
  have keep_candidate_vbmm_1_53 : MemoryAs s53 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame53 (by decide) keep_candidate_vbmm_1_52
  have keep_candidate_vcat_2_53 : MemoryAs s53 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame53 (by decide) keep_candidate_vcat_2_52
  have keep_candidate_vcat_3_53 : MemoryAs s53 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame53 (by decide) words52
  exact ⟨s53,trace53,words53,keep_candidate_vto_copy_6_53,keep_candidate_vbmm_1_53,keep_candidate_vcat_2_53,keep_candidate_vcat_3_53⟩

theorem candidate_score_stage_53 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (words52 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (keep_candidate_vto_copy_6_52 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vbmm_1_52 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vcat_2_52 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0))))) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate53.surfaceBody s t ∧
      MemoryAs t "candidate_vto_copy_20" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) ∧
      MemoryAs t "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) := by
  obtain ⟨t,ran,words53,keep_candidate_vto_copy_6_53,keep_candidate_vbmm_1_53,keep_candidate_vcat_2_53,keep_candidate_vcat_3_53⟩ :=
    candidate_score_stage_53_at rest b fit 262144 (Nat.le_refl _) s
      words52 keep_candidate_vto_copy_6_52 keep_candidate_vbmm_1_52 keep_candidate_vcat_2_52
  exact ⟨t,trace_at_source ((congrArg ComputeKernel.surfaceBody widthCandidate53_exact)) ran,words53,keep_candidate_vto_copy_6_53,keep_candidate_vbmm_1_53,keep_candidate_vcat_2_53,keep_candidate_vcat_3_53⟩

#axiomsClean candidate_score_stage_53

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
