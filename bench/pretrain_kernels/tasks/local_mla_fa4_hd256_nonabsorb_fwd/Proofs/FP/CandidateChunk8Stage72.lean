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

attribute [local irreducible] runCandidate72 in
private theorem candidate_softmax_stage_72_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (hasAll : 131072 ≤ rows) (s : State Word)
    (words71 : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a=>fp (newCausalHDWord a)))
    (keep_candidate_vbmm_1_71 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_71 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_71 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate72 rows).surfaceBody s t ∧
      FirstHeadRows t "candidate_vsoftmax_1" 8 (fun j=>fp (firstProbability j)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack72 := runCandidate72 primitive rows s
  let s72 := pack72.val
  have trace72 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate72 rows).surfaceBody s s72 :=
    ⟨pack72.property, safeCandidate72 primitive rows s b (fit "candidate_vmasked_fill_3" 131072 (by decide)) fits (fits.trans (fit "candidate_vsoftmax_1" 131072 (by decide)))⟩
  have frame72 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vsoftmax_1" ∨ rows≤off → s72.mem x off=s.mem x off :=
    frameCandidate72 primitive rows s
  have words72 : FirstHeadRows s72 "candidate_vsoftmax_1" 8 (fun j=>fp (firstProbability j)) := by
    intro g j
    have group := g.isLt
    have lane := j.isLt
    exact stageWordsCandidate72 (projectionRest rest) rows s words71 g j (by omega)
  have keep_candidate_vbmm_1_72 : MemoryAs s72 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame72 (by decide) keep_candidate_vbmm_1_71
  have keep_candidate_vbmm_3_72 : WideFirstHeadRows s72 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame72 (by decide) keep_candidate_vbmm_3_71
  have keep_candidate_vto_copy_6_72 : MemoryAs s72 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame72 (by decide) keep_candidate_vto_copy_6_71
  exact ⟨s72,trace72,words72,keep_candidate_vbmm_1_72,keep_candidate_vbmm_3_72,keep_candidate_vto_copy_6_72⟩

theorem candidate_softmax_stage_72 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words71 : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a=>fp (newCausalHDWord a)))
    (keep_candidate_vbmm_1_71 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_71 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_71 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate72.surfaceBody s t ∧
      FirstHeadRows t "candidate_vsoftmax_1" 8 (fun j=>fp (firstProbability j)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, words72, keep_candidate_vbmm_1_72, keep_candidate_vbmm_3_72, keep_candidate_vto_copy_6_72⟩ :=
    candidate_softmax_stage_72_at rest b fit 131072 (Nat.le_refl _) (Nat.le_refl _) s
      words71 keep_candidate_vbmm_1_71 keep_candidate_vbmm_3_71 keep_candidate_vto_copy_6_71
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate72_exact).trans candidate72_shared.symm) trace, words72, keep_candidate_vbmm_1_72, keep_candidate_vbmm_3_72, keep_candidate_vto_copy_6_72⟩


#axiomsClean candidate_softmax_stage_72

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
