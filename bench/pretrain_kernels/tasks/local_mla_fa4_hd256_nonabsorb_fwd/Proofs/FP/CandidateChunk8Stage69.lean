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

attribute [local irreducible] runCandidate69 in
private theorem candidate_softmax_stage_69_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (rows : Nat) (fits : rows ≤ 128) (s : State Word)
    (words68 : MemoryAs s "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128)))
    (keep_candidate_vbmm_1_68 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_68 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_68 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_20_68 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b (NonAbsorbWideScore.widthCandidate69 rows).surfaceBody s t ∧
      MemoryAs t "candidate_vsub_3" rows (fun a=>signed (a : Int)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  let pack69 := runCandidate69 primitive rows s
  let s69 := pack69.val
  have trace69 : Trace (model primitive) b (NonAbsorbWideScore.widthCandidate69 rows).surfaceBody s s69 :=
    ⟨pack69.property, safeCandidate69 primitive rows s b (fit "candidate_vadd_7" 128 (by decide)) fits (fits.trans (fit "candidate_vsub_3" 128 (by decide)))⟩
  have frame69 : ∀ (x : RegionName) (off : Nat), x≠"candidate_vsub_3" ∨ rows≤off → s69.mem x off=s.mem x off :=
    frameCandidate69 primitive rows s
  have words69 : MemoryAs s69 "candidate_vsub_3" rows (fun a=>signed (a : Int)) := stageWordsCandidate69 primitive rows s fits words68
  have keep_candidate_vbmm_1_69 : MemoryAs s69 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame69 (by decide) keep_candidate_vbmm_1_68
  have keep_candidate_vbmm_3_69 : WideFirstHeadRows s69 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame69 (by decide) keep_candidate_vbmm_3_68
  have keep_candidate_vto_copy_6_69 : MemoryAs s69 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame69 (by decide) keep_candidate_vto_copy_6_68
  have keep_candidate_vmul_20_69 : MemoryAs s69 "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) :=
    memory_preserve frame69 (by decide) keep_candidate_vmul_20_68
  exact ⟨s69,trace69,words69,keep_candidate_vbmm_1_69,keep_candidate_vbmm_3_69,keep_candidate_vto_copy_6_69,keep_candidate_vmul_20_69⟩

theorem candidate_softmax_stage_69 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (words68 : MemoryAs s "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128)))
    (keep_candidate_vbmm_1_68 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (keep_candidate_vbmm_3_68 : WideFirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf plus16))
    (keep_candidate_vto_copy_6_68 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16))
    (keep_candidate_vmul_20_68 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b candidate69.surfaceBody s t ∧
      MemoryAs t "candidate_vsub_3" 128 (fun a=>signed (a : Int)) ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledHDScore) := by
  obtain ⟨t, trace, words69, keep_candidate_vbmm_1_69, keep_candidate_vbmm_3_69, keep_candidate_vto_copy_6_69, keep_candidate_vmul_20_69⟩ :=
    candidate_softmax_stage_69_at rest b fit 128 (Nat.le_refl _) s
      words68 keep_candidate_vbmm_1_68 keep_candidate_vbmm_3_68 keep_candidate_vto_copy_6_68 keep_candidate_vmul_20_68
  exact ⟨t, trace_at_source ((congrArg ComputeKernel.surfaceBody NonAbsorbWideScore.widthCandidate69_exact).trans candidate69_shared.symm) trace, words69, keep_candidate_vbmm_1_69, keep_candidate_vbmm_3_69, keep_candidate_vto_copy_6_69, keep_candidate_vmul_20_69⟩


#axiomsClean candidate_softmax_stage_69

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
