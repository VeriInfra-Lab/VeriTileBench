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

attribute [local irreducible] runCandidate70 in
private theorem candidate_softmax_stage_70_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 16384) (s : State Word)
    (words69 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int)))
    (keep_candidate_vbmm_1_69 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_69 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_69 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_20_69 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate70 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vgt_1" rows (fun a=>predicate (causalOff a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack70 := runCandidate70 primitive rows s
  let s70 := pack70.val
  have trace70 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate70 rows).surfaceBody s s70 :=
    ⟨pack70.property, safeCandidate70 primitive rows s b (fit "candidate_vsub_3" 128 (by decide)) fits (fits.trans (fit "candidate_vgt_1" 16384 (by decide)))⟩
  have frame70 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vgt_1" ∨ rows≤off → s70.mem x off=s.mem x off :=
    frameCandidate70 primitive rows s
  have words70 : MemoryAs s70 "candidate_vgt_1" rows (fun a=>predicate (causalOff a)) := stageWordsCandidate70 primitive rows s fits words69
  have keep_candidate_vbmm_1_70 : MemoryAs s70 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame70 (by decide) keep_candidate_vbmm_1_69
  have keep_candidate_vbmm_3_70 : WideFirstHeadRows s70 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame70 (by decide) keep_candidate_vbmm_3_69
  have keep_candidate_vto_copy_6_70 : MemoryAs s70 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame70 (by decide) keep_candidate_vto_copy_6_69
  have keep_candidate_vmul_20_70 : MemoryAs s70 "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) :=
    memory_preserve frame70 (by decide) keep_candidate_vmul_20_69
  exact ⟨s70,trace70,words70,keep_candidate_vbmm_1_70,keep_candidate_vbmm_3_70,keep_candidate_vto_copy_6_70,keep_candidate_vmul_20_70⟩

theorem candidate_softmax_stage_70 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words69 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int)))
    (keep_candidate_vbmm_1_69 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_69 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_69 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_20_69 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate70.surfaceBody s t ∧
      MemoryAs t "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) := by
  obtain ⟨t, trace, words70, keep_candidate_vbmm_1_70, keep_candidate_vbmm_3_70, keep_candidate_vto_copy_6_70, keep_candidate_vmul_20_70⟩ :=
    candidate_softmax_stage_70_at rest b fit 16384 (Nat.le_refl _) s
      words69 keep_candidate_vbmm_1_69 keep_candidate_vbmm_3_69 keep_candidate_vto_copy_6_69 keep_candidate_vmul_20_69
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate70_exact).trans candidate70_shared.symm) trace, words70, keep_candidate_vbmm_1_70, keep_candidate_vbmm_3_70, keep_candidate_vto_copy_6_70, keep_candidate_vmul_20_70⟩


#axiomsClean candidate_softmax_stage_70

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
