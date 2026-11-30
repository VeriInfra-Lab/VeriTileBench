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

private theorem trace_at_source {M : Algebra Word} {b : RegionName → Nat}
    {code pinned : List ComputeStmt} {s t : State Word}
    (same : code = pinned) (ran : Trace M b code s t) :
    Trace M b pinned s t := same ▸ ran

attribute [local irreducible] runCandidate71 in
private theorem candidate_softmax_stage_71_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (s : State Word)
    (words70 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vbmm_1_70 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_70 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_70 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_20_70 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate71 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vmasked_fill_3" rows (fun a=>fp (newCausalHDWord a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack71 := runCandidate71 primitive rows s
  let s71 := pack71.val
  have trace71 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate71 rows).surfaceBody s s71 :=
    ⟨pack71.property, safeCandidate71 primitive rows s b (fit "candidate_vgt_1" 16384 (by decide)) (fit "candidate_vmul_20" 131072 (by decide)) fits (fits.trans (fit "candidate_vmasked_fill_3" 131072 (by decide)))⟩
  have frame71 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmasked_fill_3" ∨ rows≤off → s71.mem x off=s.mem x off :=
    frameCandidate71 primitive rows s
  have words71 : MemoryAs s71 "candidate_vmasked_fill_3" rows (fun a=>fp (newCausalHDWord a)) := stageWordsCandidate71 primitive rows s fits words70 keep_candidate_vmul_20_70
  have keep_candidate_vbmm_1_71 : MemoryAs s71 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame71 (by decide) keep_candidate_vbmm_1_70
  have keep_candidate_vbmm_3_71 : WideFirstHeadRows s71 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame71 (by decide) keep_candidate_vbmm_3_70
  have keep_candidate_vto_copy_6_71 : MemoryAs s71 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame71 (by decide) keep_candidate_vto_copy_6_70
  exact ⟨s71,trace71,words71,keep_candidate_vbmm_1_71,keep_candidate_vbmm_3_71,keep_candidate_vto_copy_6_71⟩

theorem candidate_softmax_stage_71 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words70 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (keep_candidate_vbmm_1_70 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_70 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_70 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_20_70 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate71.surfaceBody s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun a=>fp (newCausalHDWord a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, words71, keep_candidate_vbmm_1_71, keep_candidate_vbmm_3_71, keep_candidate_vto_copy_6_71⟩ :=
    candidate_softmax_stage_71_at rest b fit 131072 (Nat.le_refl _) s
      words70 keep_candidate_vbmm_1_70 keep_candidate_vbmm_3_70 keep_candidate_vto_copy_6_70 keep_candidate_vmul_20_70
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate71_exact).trans candidate71_shared.symm) trace, words71, keep_candidate_vbmm_1_71, keep_candidate_vbmm_3_71, keep_candidate_vto_copy_6_71⟩


#axiomsClean candidate_softmax_stage_71

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
