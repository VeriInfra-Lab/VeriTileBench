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

attribute [local irreducible] runCandidate68 in
private theorem candidate_softmax_stage_68_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 128) (s : State Word)
    (words67 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore))
    (keep_candidate_vbmm_1_67 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_67 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_67 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate68 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vadd_7" rows (fun a=>signed ((a : Int)+128)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack68 := runCandidate68 primitive rows s
  let s68 := pack68.val
  have trace68 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate68 rows).surfaceBody s s68 :=
    ⟨pack68.property, safeCandidate68 primitive rows s b fits (fits.trans (fit "candidate_vadd_7" 128 (by decide)))⟩
  have frame68 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vadd_7" ∨ rows≤off → s68.mem x off=s.mem x off :=
    frameCandidate68 primitive rows s
  have words68 : MemoryAs s68 "candidate_vadd_7" rows (fun a=>signed ((a : Int)+128)) := stageWordsCandidate68 primitive rows s fits
  have keep_candidate_vbmm_1_68 : MemoryAs s68 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame68 (by decide) keep_candidate_vbmm_1_67
  have keep_candidate_vbmm_3_68 : WideFirstHeadRows s68 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame68 (by decide) keep_candidate_vbmm_3_67
  have keep_candidate_vto_copy_6_68 : MemoryAs s68 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame68 (by decide) keep_candidate_vto_copy_6_67
  have keep_candidate_vmul_20_68 : MemoryAs s68 "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) :=
    memory_preserve frame68 (by decide) words67
  exact ⟨s68,trace68,words68,keep_candidate_vbmm_1_68,keep_candidate_vbmm_3_68,keep_candidate_vto_copy_6_68,keep_candidate_vmul_20_68⟩

theorem candidate_softmax_stage_68 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words67 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore))
    (keep_candidate_vbmm_1_67 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_67 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_67 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate68.surfaceBody s t ∧
      MemoryAs t "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) := by
  obtain ⟨t, trace, words68, keep_candidate_vbmm_1_68, keep_candidate_vbmm_3_68, keep_candidate_vto_copy_6_68, keep_candidate_vmul_20_68⟩ :=
    candidate_softmax_stage_68_at rest b fit 128 (Nat.le_refl _) s
      words67 keep_candidate_vbmm_1_67 keep_candidate_vbmm_3_67 keep_candidate_vto_copy_6_67
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate68_exact).trans candidate68_shared.symm) trace, words68, keep_candidate_vbmm_1_68, keep_candidate_vbmm_3_68, keep_candidate_vto_copy_6_68, keep_candidate_vmul_20_68⟩


#axiomsClean candidate_softmax_stage_68

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
