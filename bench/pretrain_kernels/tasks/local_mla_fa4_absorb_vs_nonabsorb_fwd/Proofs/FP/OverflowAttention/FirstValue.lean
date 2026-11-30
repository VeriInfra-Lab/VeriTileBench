import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.PackedHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Values
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.FA4MLA (positiveInfinity negativeInfinity nan32)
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

attribute [local irreducible] runCandidate64 model ComputeKernel.surfaceBody in
private theorem phase64_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (input : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (witnessHead Bool.true (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b (widthCandidate64 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_23" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_23" rows (fun a => fp (witnessHead32 Bool.true (decide (a % 192 = 0)))) := by
  let output := runCandidate64 M rows s
  have cap : rows ≤ b "candidate_vto_copy_23" :=
    rowsFit.trans (fit "candidate_vto_copy_23" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate64 rows).surfaceBody s output.val :=
    ⟨output.property, safeCandidate64 M rows s b (fit "candidate_vcat_2" 393216 (by decide)) rowsFit cap⟩
  exact ⟨output.val, ran, frameCandidate64 M rows s, stageWordsCandidate64 M rows s rowsFit input⟩

private theorem phase64 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (input : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (witnessHead Bool.true (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate64.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_23" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_23" 196608 (fun a => fp (witnessHead32 Bool.true (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase64_at M b fit s 196608 (Nat.le_refl _) input
  have exactRun := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate64_exact) ran
  exact ⟨t, exactRun, frame, words⟩

attribute [local irreducible] runCandidate65 model ComputeKernel.surfaceBody in
private theorem phase65_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (input : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (witnessHead Bool.false (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b (widthCandidate65 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_24" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_24" rows (fun a => fp (witnessHead32 Bool.false (decide (a % 192 = 0)))) := by
  let output := runCandidate65 M rows s
  have cap : rows ≤ b "candidate_vto_copy_24" :=
    rowsFit.trans (fit "candidate_vto_copy_24" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate65 rows).surfaceBody s output.val :=
    ⟨output.property, safeCandidate65 M rows s b (fit "candidate_vcat_3" 393216 (by decide)) rowsFit cap⟩
  exact ⟨output.val, ran, frameCandidate65 M rows s, stageWordsCandidate65 M rows s rowsFit input⟩

private theorem phase65 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (input : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (witnessHead Bool.false (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate65.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_24" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_24" 196608 (fun a => fp (witnessHead32 Bool.false (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase65_at M b fit s 196608 (Nat.le_refl _) input
  have exactRun := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate65_exact) ran
  exact ⟨t, exactRun, frame, words⟩

theorem candidate_chunk7 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 262144 (fun a=>bf plus16))
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))))
    (mem_candidate_vto_copy_22 : FirstHeadRows s "candidate_vto_copy_22" 8 (fun j=>bf (overflowWeight j)))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate63.surfaceBody ++
      candidate64.surfaceBody ++
      candidate65.surfaceBody ++
      candidate66.surfaceBody) s t ∧
      MemoryAs t "candidate_vbmm_1" 262144 (fun a=>bf plus16) ∧
      FirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf nan16) ∧
      MemoryAs t "candidate_vbmm_4" 131072 (fun _=>fp positiveInfinity) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) := by
  let primitive := witnessRest rest
  obtain ⟨s63, trace63, frame63, words63⟩ := runOutputCandidate63 primitive b s mem_candidate_vto_copy_22 mem_candidate_vbmm_1 (fit "candidate_vto_copy_22" 131072 (by decide)) (fit "candidate_vbmm_1" 262144 (by decide)) (fit "candidate_vbmm_3" 131072 (by decide))
  have keep_candidate_vbmm_1_63 : MemoryAs s63 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame63 (by decide) mem_candidate_vbmm_1
  have keep_candidate_vcat_2_63 : MemoryAs s63 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame63 (by decide) mem_candidate_vcat_2
  have keep_candidate_vcat_3_63 : MemoryAs s63 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame63 (by decide) mem_candidate_vcat_3
  have keep_candidate_vto_copy_6_63 : MemoryAs s63 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame63 (by decide) mem_candidate_vto_copy_6
  obtain ⟨s64, trace64, frame64, words64⟩ :=
    phase64 primitive b fit s63 keep_candidate_vcat_2_63
  have keep_candidate_vbmm_1_64 : MemoryAs s64 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame64 (by decide) keep_candidate_vbmm_1_63
  have keep_candidate_vcat_3_64 : MemoryAs s64 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame64 (by decide) keep_candidate_vcat_3_63
  have keep_candidate_vto_copy_6_64 : MemoryAs s64 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame64 (by decide) keep_candidate_vto_copy_6_63
  have keep_candidate_vbmm_3_64 : FirstHeadRows s64 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame64 (by decide) words63
  obtain ⟨s65, trace65, frame65, words65⟩ :=
    phase65 primitive b fit s64 keep_candidate_vcat_3_64
  have keep_candidate_vbmm_1_65 : MemoryAs s65 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame65 (by decide) keep_candidate_vbmm_1_64
  have keep_candidate_vto_copy_6_65 : MemoryAs s65 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame65 (by decide) keep_candidate_vto_copy_6_64
  have keep_candidate_vbmm_3_65 : FirstHeadRows s65 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame65 (by decide) keep_candidate_vbmm_3_64
  have keep_candidate_vto_copy_23_65 : MemoryAs s65 "candidate_vto_copy_23" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))) :=
    memory_preserve frame65 (by decide) words64
  obtain ⟨s66, trace66, frame66, words66⟩ := runScoreCandidate66 primitive b s65 keep_candidate_vto_copy_23_65 words65 (fit "candidate_vto_copy_23" 196608 (by decide)) (fit "candidate_vto_copy_24" 196608 (by decide)) (fit "candidate_vbmm_4" 131072 (by decide))
  have keep_candidate_vbmm_1_66 : MemoryAs s66 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame66 (by decide) keep_candidate_vbmm_1_65
  have keep_candidate_vto_copy_6_66 : MemoryAs s66 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame66 (by decide) keep_candidate_vto_copy_6_65
  have keep_candidate_vbmm_3_66 : FirstHeadRows s66 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame66 (by decide) keep_candidate_vbmm_3_65
  exact ⟨s66,trace63.concat (trace64.concat (trace65.concat (trace66))),keep_candidate_vbmm_1_66,keep_candidate_vbmm_3_66,words66,keep_candidate_vto_copy_6_66⟩

#axiomsClean candidate_chunk7

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
