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

attribute [local irreducible] runCandidate73 in
private theorem candidate_softmax_stage_73_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (hasAll : 131072 ≤ rows) (s : State Word)
    (words72 : FirstHeadRows s "candidate_vsoftmax_1" 8 (fun j=>fp (firstProbability j)))
    (keep_candidate_vbmm_1_72 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_72 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_72 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate73 rows).surfaceBody s t ∧
      FirstHeadRows t "candidate_vto_copy_25" 8 (fun j=>bf (weight16 j)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack73 := runCandidate73 primitive rows s
  let s73 := pack73.val
  have trace73 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate73 rows).surfaceBody s s73 :=
    ⟨pack73.property, safeCandidate73 primitive rows s b (fit "candidate_vsoftmax_1" 131072 (by decide)) fits (fits.trans (fit "candidate_vto_copy_25" 131072 (by decide)))⟩
  have frame73 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vto_copy_25" ∨ rows≤off → s73.mem x off=s.mem x off :=
    frameCandidate73 primitive rows s
  have words73 : FirstHeadRows s73 "candidate_vto_copy_25" 8 (fun j=>bf (weight16 j)) := stageWordsCandidate73 primitive rows s hasAll words72
  have keep_candidate_vbmm_1_73 : MemoryAs s73 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame73 (by decide) keep_candidate_vbmm_1_72
  have keep_candidate_vbmm_3_73 : WideFirstHeadRows s73 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame73 (by decide) keep_candidate_vbmm_3_72
  have keep_candidate_vto_copy_6_73 : MemoryAs s73 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame73 (by decide) keep_candidate_vto_copy_6_72
  exact ⟨s73,trace73,words73,keep_candidate_vbmm_1_73,keep_candidate_vbmm_3_73,keep_candidate_vto_copy_6_73⟩

theorem candidate_softmax_stage_73 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words72 : FirstHeadRows s "candidate_vsoftmax_1" 8 (fun j=>fp (firstProbability j)))
    (keep_candidate_vbmm_1_72 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_72 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_72 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate73.surfaceBody s t ∧
      FirstHeadRows t "candidate_vto_copy_25" 8 (fun j=>bf (weight16 j)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, words73, keep_candidate_vbmm_1_73, keep_candidate_vbmm_3_73, keep_candidate_vto_copy_6_73⟩ :=
    candidate_softmax_stage_73_at rest b fit 131072 (Nat.le_refl _) (Nat.le_refl _) s
      words72 keep_candidate_vbmm_1_72 keep_candidate_vbmm_3_72 keep_candidate_vto_copy_6_72
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate73_exact).trans candidate73_shared.symm) trace, words73, keep_candidate_vbmm_1_73, keep_candidate_vbmm_3_73, keep_candidate_vto_copy_6_73⟩


#axiomsClean candidate_softmax_stage_73

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
