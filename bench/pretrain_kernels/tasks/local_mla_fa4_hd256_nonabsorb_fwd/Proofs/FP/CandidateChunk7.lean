import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.HeadConcatValues
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.StageReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ProjectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate63OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Candidate66ScoreLoop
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

attribute [local irreducible] runCandidate64 in
private theorem widen_head_64 (rest : Algebra Word) (bounds : RegionName → Nat)
    (s : State Word) (rows : Nat) (rowFit : rows ≤ 262144)
    (inputBound : 524288 ≤ bounds "candidate_vcat_2") (outputBound : rows ≤ bounds "candidate_vto_copy_23")
    (words : MemoryAs s "candidate_vcat_2" 524288 (fun a => bf (headLane Bool.true (decide (a % 256 = 0))))) :
    ∃ t, Trace (projectionModel rest) bounds (widthCandidate64 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vto_copy_23" ∨ rows ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "candidate_vto_copy_23" rows (fun a => fp (headLane32 Bool.true (decide (a % 256 = 0)))) := by
  let r := runCandidate64 rest rows s
  exact ⟨r.val, ⟨r.property, safeCandidate64 rest rows s bounds inputBound rowFit outputBound⟩,
    frameCandidate64 rest rows s, stageWordsCandidate64 rest rows s words⟩

attribute [local irreducible] runCandidate65 in
private theorem widen_head_65 (rest : Algebra Word) (bounds : RegionName → Nat)
    (s : State Word) (rows : Nat) (rowFit : rows ≤ 262144)
    (inputBound : 524288 ≤ bounds "candidate_vcat_3") (outputBound : rows ≤ bounds "candidate_vto_copy_24")
    (words : MemoryAs s "candidate_vcat_3" 524288 (fun a => bf (headLane Bool.false (decide (a % 256 = 0))))) :
    ∃ t, Trace (projectionModel rest) bounds (widthCandidate65 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (off : Nat), r ≠ "candidate_vto_copy_24" ∨ rows ≤ off → t.mem r off = s.mem r off) ∧
      MemoryAs t "candidate_vto_copy_24" rows (fun a => fp (headLane32 Bool.false (decide (a % 256 = 0)))) := by
  let r := runCandidate65 rest rows s
  exact ⟨r.val, ⟨r.property, safeCandidate65 rest rows s bounds inputBound rowFit outputBound⟩,
    frameCandidate65 rest rows s, stageWordsCandidate65 rest rows s words⟩

theorem candidate_chunk7 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 524288 (fun a=>bf plus16))
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))))
    (mem_candidate_vto_copy_22 : FirstHeadRows s "candidate_vto_copy_22" 8 (fun j=>bf (weight16 j)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 1048576 (fun i => bf plus16)) :
    ∃ t, Trace (projectionModel (witnessRest rest)) b
      (candidate63.surfaceBody ++
      (candidate64.surfaceBody ++
      (candidate65.surfaceBody ++
      (candidate66.surfaceBody)))) s t ∧
      MemoryAs t "candidate_vbmm_1" 524288 (fun a=>bf plus16) ∧
      WideFirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf plus16) ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _=>fp scoreWord) ∧
      MemoryAs t "candidate_vto_copy_6" 1048576 (fun i => bf plus16) := by
  let stageModel := witnessRest rest
  let primitive := projectionRest stageModel
  obtain ⟨s63, trace63, frame63, words63⟩ := runOutputCandidate63 stageModel b s mem_candidate_vto_copy_22 mem_candidate_vbmm_1 (fit "candidate_vto_copy_22" 131072 (by decide)) (fit "candidate_vbmm_1" 524288 (by decide)) (fit "candidate_vbmm_3" 262144 (by decide))
  have keep_candidate_vbmm_1_63 : MemoryAs s63 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame63 (by decide) mem_candidate_vbmm_1
  have keep_candidate_vcat_2_63 : MemoryAs s63 "candidate_vcat_2" 524288 (fun a=>bf (headLane Bool.true (decide (a%256=0)))) :=
    memory_preserve frame63 (by decide) mem_candidate_vcat_2
  have keep_candidate_vcat_3_63 : MemoryAs s63 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame63 (by decide) mem_candidate_vcat_3
  have keep_candidate_vto_copy_6_63 : MemoryAs s63 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame63 (by decide) mem_candidate_vto_copy_6
  obtain ⟨s64, widened64, frame64, words64⟩ :=
    widen_head_64 stageModel b s63 262144 (Nat.le_refl _)
      (fit "candidate_vcat_2" 524288 (by decide)) (fit "candidate_vto_copy_23" 262144 (by decide)) keep_candidate_vcat_2_63
  have trace64 := trace_at_source (congrArg ComputeKernel.surfaceBody widthCandidate64_exact) widened64
  have keep_candidate_vbmm_1_64 : MemoryAs s64 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame64 (by decide) keep_candidate_vbmm_1_63
  have keep_candidate_vcat_3_64 : MemoryAs s64 "candidate_vcat_3" 524288 (fun a=>bf (headLane Bool.false (decide (a%256=0)))) :=
    memory_preserve frame64 (by decide) keep_candidate_vcat_3_63
  have keep_candidate_vto_copy_6_64 : MemoryAs s64 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame64 (by decide) keep_candidate_vto_copy_6_63
  have keep_candidate_vbmm_3_64 : WideFirstHeadRows s64 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame64 (by decide) words63
  obtain ⟨s65, widened65, frame65, words65⟩ :=
    widen_head_65 stageModel b s64 262144 (Nat.le_refl _)
      (fit "candidate_vcat_3" 524288 (by decide)) (fit "candidate_vto_copy_24" 262144 (by decide)) keep_candidate_vcat_3_64
  have trace65 := trace_at_source (congrArg ComputeKernel.surfaceBody widthCandidate65_exact) widened65
  have keep_candidate_vbmm_1_65 : MemoryAs s65 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame65 (by decide) keep_candidate_vbmm_1_64
  have keep_candidate_vto_copy_6_65 : MemoryAs s65 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame65 (by decide) keep_candidate_vto_copy_6_64
  have keep_candidate_vbmm_3_65 : WideFirstHeadRows s65 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame65 (by decide) keep_candidate_vbmm_3_64
  have keep_candidate_vto_copy_23_65 : MemoryAs s65 "candidate_vto_copy_23" 262144 (fun a=>fp (headLane32 Bool.true (decide (a%256=0)))) :=
    memory_preserve frame65 (by decide) words64
  obtain ⟨s66, trace66, frame66, words66⟩ := runScoreCandidate66 stageModel b s65 keep_candidate_vto_copy_23_65 words65 (fit "candidate_vto_copy_23" 262144 (by decide)) (fit "candidate_vto_copy_24" 262144 (by decide)) (fit "candidate_vbmm_4" 131072 (by decide))
  have keep_candidate_vbmm_1_66 : MemoryAs s66 "candidate_vbmm_1" 524288 (fun a=>bf plus16) :=
    memory_preserve frame66 (by decide) keep_candidate_vbmm_1_65
  have keep_candidate_vto_copy_6_66 : MemoryAs s66 "candidate_vto_copy_6" 1048576 (fun i => bf plus16) :=
    memory_preserve frame66 (by decide) keep_candidate_vto_copy_6_65
  have keep_candidate_vbmm_3_66 : WideFirstHeadRows s66 "candidate_vbmm_3" 8 (fun _=>bf plus16) :=
    wide_heads_preserve frame66 (by decide) keep_candidate_vbmm_3_65
  exact ⟨s66,trace63.concat (trace64.concat (trace65.concat (trace66))),keep_candidate_vbmm_1_66,keep_candidate_vbmm_3_66,words66,keep_candidate_vto_copy_6_66⟩

#axiomsClean candidate_chunk7

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
