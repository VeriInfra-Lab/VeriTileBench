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

attribute [local irreducible] runCandidate67 in
private theorem candidate_softmax_stage_67_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 131072) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (mem_candidate_vbmm_3 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp scoreWord))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (widthCandidate67 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vmul_20" rows (fun a=>fp scaledHDScore) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack67 := runCandidate67 stageModel rows s
  let s67 := pack67.val
  have trace67 : Trace (model primitive) b (widthCandidate67 rows).surfaceBody s s67 :=
    ⟨pack67.property, safeCandidate67 stageModel rows s b (fit "candidate_vbmm_4" 131072 (by decide)) fits (fits.trans (fit "candidate_vmul_20" 131072 (by decide)))⟩
  have frame67 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vmul_20" ∨ rows≤off → s67.mem x off=s.mem x off :=
    frameCandidate67 stageModel rows s
  have words67 : MemoryAs s67 "candidate_vmul_20" rows (fun a=>fp scaledHDScore) := stageWordsCandidate67 stageModel rows s fits mem_candidate_vbmm_4
  have keep_candidate_vbmm_1_67 : MemoryAs s67 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame67 (by decide) mem_candidate_vbmm_1
  have keep_candidate_vbmm_3_67 : WideFirstHeadRows s67 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame67 (by decide) mem_candidate_vbmm_3
  have keep_candidate_vto_copy_6_67 : MemoryAs s67 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame67 (by decide) mem_candidate_vto_copy_6
  exact ⟨s67,trace67,words67,keep_candidate_vbmm_1_67,keep_candidate_vbmm_3_67,keep_candidate_vto_copy_6_67⟩

theorem candidate_softmax_stage_67 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (mem_candidate_vbmm_3 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp scoreWord))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate67.surfaceBody s t ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  obtain ⟨t, trace, words67, keep_candidate_vbmm_1_67, keep_candidate_vbmm_3_67, keep_candidate_vto_copy_6_67⟩ :=
    candidate_softmax_stage_67_at rest b fit 131072 (Nat.le_refl _) s
      mem_candidate_vbmm_1 mem_candidate_vbmm_3 mem_candidate_vbmm_4 mem_candidate_vto_copy_6
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody widthCandidate67_exact)) trace, words67, keep_candidate_vbmm_1_67, keep_candidate_vbmm_3_67, keep_candidate_vto_copy_6_67⟩


#axiomsClean candidate_softmax_stage_67

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
