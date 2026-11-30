import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Logits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Probabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate58ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate59ScoreWords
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

attribute [local irreducible] runCandidate56 model ComputeKernel.surfaceBody in
private theorem phase56_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vbmm_2" 131072 (fun a=>fp positiveInfinity)) :
    ∃ t, Trace (model M) b (widthCandidate56 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_19" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_19" rows (fun a=>fp positiveInfinity) := by
  let t := runCandidate56 M rows s
  have cap : rows ≤ b "candidate_vmul_19" := rowsFit.trans (fit "candidate_vmul_19" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate56 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate56 M rows s b (fit "candidate_vbmm_2" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate56 M rows s, stageWordsCandidate56 M rows s rowsFit input0⟩

private theorem phase56 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_2" 131072 (fun a=>fp positiveInfinity)) :
    ∃ t, Trace (model M) b candidate56.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_19" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp positiveInfinity) := by
  obtain ⟨t, ran, frame, words⟩ := phase56_at M b fit s 131072 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate56_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate57 model ComputeKernel.surfaceBody in
private theorem phase57_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128)
 :
    ∃ t, Trace (model M) b (widthCandidate57 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vadd_6" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vadd_6" rows (fun a=>signed ((a : Int)+128)) := by
  let t := runCandidate57 M rows s
  have cap : rows ≤ b "candidate_vadd_6" := rowsFit.trans (fit "candidate_vadd_6" 128 (by decide))
  have ran : Trace (model M) b (widthCandidate57 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate57 M rows s b  rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate57 M rows s, stageWordsCandidate57 M rows s rowsFit ⟩

private theorem phase57 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
 :
    ∃ t, Trace (model M) b candidate57.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vadd_6" ∨ 128 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128)) := by
  obtain ⟨t, ran, frame, words⟩ := phase57_at M b fit s 128 (Nat.le_refl _)
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate57_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate58 model ComputeKernel.surfaceBody in
private theorem phase58_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128)
    (input0 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model M) b (widthCandidate58 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsub_2" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vsub_2" rows (fun a=>signed (a : Int)) := by
  let t := runCandidate58 M rows s
  have cap : rows ≤ b "candidate_vsub_2" := rowsFit.trans (fit "candidate_vsub_2" 128 (by decide))
  have ran : Trace (model M) b (widthCandidate58 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate58 M rows s b (fit "candidate_vadd_6" 128 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate58 M rows s, stageWordsCandidate58 M rows s rowsFit input0⟩

private theorem phase58 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_6" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model M) b candidate58.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsub_2" ∨ 128 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vsub_2" 128 (fun a=>signed (a : Int)) := by
  obtain ⟨t, ran, frame, words⟩ := phase58_at M b fit s 128 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate58_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate59 model ComputeKernel.surfaceBody in
private theorem phase59_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 16384)
    (input0 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model M) b (widthCandidate59 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vgt" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vgt" rows (fun a=>predicate (causalOff a)) := by
  let t := runCandidate59 M rows s
  have cap : rows ≤ b "candidate_vgt" := rowsFit.trans (fit "candidate_vgt" 16384 (by decide))
  have ran : Trace (model M) b (widthCandidate59 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate59 M rows s b (fit "candidate_vsub_2" 128 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate59 M rows s, stageWordsCandidate59 M rows s rowsFit input0⟩

private theorem phase59 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vsub_2" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model M) b candidate59.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vgt" ∨ 16384 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vgt" 16384 (fun a=>predicate (causalOff a)) := by
  obtain ⟨t, ran, frame, words⟩ := phase59_at M b fit s 16384 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate59_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate60 model ComputeKernel.surfaceBody in
private theorem phase60_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (input1 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp positiveInfinity)) :
    ∃ t, Trace (model M) b (widthCandidate60 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_2" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_2" rows (fun a=>fp (overflowLogit a)) := by
  let t := runCandidate60 M rows s
  have cap : rows ≤ b "candidate_vmasked_fill_2" := rowsFit.trans (fit "candidate_vmasked_fill_2" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate60 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate60 M rows s b (fit "candidate_vgt" 16384 (by decide)) (fit "candidate_vmul_19" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate60 M rows s, stageWordsCandidate60 M rows s rowsFit input0 input1⟩

private theorem phase60 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (input1 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp positiveInfinity)) :
    ∃ t, Trace (model M) b candidate60.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_2" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a=>fp (overflowLogit a)) := by
  obtain ⟨t, ran, frame, words⟩ := phase60_at M b fit s 131072 (Nat.le_refl _) input0 input1
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate60_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate61 model ComputeKernel.surfaceBody in
private theorem phase61_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a=>fp (overflowLogit a))) :
    ∃ t, Trace (model (witnessRest rest)) b (widthCandidate61 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsoftmax" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      (∀ (g : Fin 8) (j : Fin 128), g.val * 16384 + j.val < rows →
        t.mem "candidate_vsoftmax" (g.val * 16384 + j.val) = fp (overflowProbability j)) := by
  let t := runCandidate61 (witnessRest rest) rows s
  have cap : rows ≤ b "candidate_vsoftmax" := rowsFit.trans (fit "candidate_vsoftmax" 131072 (by decide))
  have ran : Trace (model (witnessRest rest)) b (widthCandidate61 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate61 (witnessRest rest) rows s b (fit "candidate_vmasked_fill_2" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate61 (witnessRest rest) rows s, stageWordsCandidate61 rest rows s input0⟩

private theorem phase61 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun a=>fp (overflowLogit a))) :
    ∃ t, Trace (model (witnessRest rest)) b candidate61.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsoftmax" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      FirstHeadRows t "candidate_vsoftmax" 8 (fun j=>fp (overflowProbability j)) := by
  obtain ⟨t, ran, frame, words⟩ := phase61_at rest b fit s 131072 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model (witnessRest rest)) b code.surfaceBody s t)
    widthCandidate61_exact) ran
  refine ⟨t, correct, frame, ?_⟩
  intro g j
  exact words g j (by have hg := g.isLt; have hj := j.isLt; omega)

attribute [local irreducible] runCandidate62 model ComputeKernel.surfaceBody in
private theorem phase62_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072) (complete : 131072 ≤ rows)
    (input0 : FirstHeadRows s "candidate_vsoftmax" 8 (fun j=>fp (overflowProbability j))) :
    ∃ t, Trace (model M) b (widthCandidate62 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_22" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      FirstHeadRows t "candidate_vto_copy_22" 8 (fun j=>bf (overflowWeight j)) := by
  let t := runCandidate62 M rows s
  have cap : rows ≤ b "candidate_vto_copy_22" := rowsFit.trans (fit "candidate_vto_copy_22" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate62 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate62 M rows s b (fit "candidate_vsoftmax" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate62 M rows s, stageWordsCandidate62 M rows s complete input0⟩

private theorem phase62 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : FirstHeadRows s "candidate_vsoftmax" 8 (fun j=>fp (overflowProbability j))) :
    ∃ t, Trace (model M) b candidate62.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_22" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      FirstHeadRows t "candidate_vto_copy_22" 8 (fun j=>bf (overflowWeight j)) := by
  obtain ⟨t, ran, frame, words⟩ := phase62_at M b fit s 131072 (Nat.le_refl _) (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate62_exact) ran
  exact ⟨t, correct, frame, words⟩


theorem candidate_chunk6 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 262144 (fun a=>bf plus16))
    (mem_candidate_vcat_2 : MemoryAs s "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))))
    (mem_candidate_vcat_3 : MemoryAs s "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))))
    (mem_candidate_vto_copy_20 : MemoryAs s "candidate_vto_copy_20" 196608 (fun a=>fp (witnessHead32 Bool.true (decide (a%192=0)))))
    (mem_candidate_vto_copy_21 : MemoryAs s "candidate_vto_copy_21" 196608 (fun a=>fp (witnessHead32 Bool.false (decide (a%192=0)))))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate55.surfaceBody ++
      candidate56.surfaceBody ++
      candidate57.surfaceBody ++
      candidate58.surfaceBody ++
      candidate59.surfaceBody ++
      candidate60.surfaceBody ++
      candidate61.surfaceBody ++
      candidate62.surfaceBody) s t ∧
      MemoryAs t "candidate_vbmm_1" 262144 (fun a=>bf plus16) ∧
      MemoryAs t "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) ∧
      MemoryAs t "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) ∧
      FirstHeadRows t "candidate_vto_copy_22" 8 (fun j=>bf (overflowWeight j)) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) := by
  let primitive := witnessRest rest
  obtain ⟨s55, trace55, frame55, words55⟩ := runScoreCandidate55 primitive b s mem_candidate_vto_copy_20 mem_candidate_vto_copy_21 (fit "candidate_vto_copy_20" 196608 (by decide)) (fit "candidate_vto_copy_21" 196608 (by decide)) (fit "candidate_vbmm_2" 131072 (by decide))
  have keep_candidate_vbmm_1_55 : MemoryAs s55 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame55 (by decide) mem_candidate_vbmm_1
  have keep_candidate_vcat_2_55 : MemoryAs s55 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame55 (by decide) mem_candidate_vcat_2
  have keep_candidate_vcat_3_55 : MemoryAs s55 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame55 (by decide) mem_candidate_vcat_3
  have keep_candidate_vto_copy_6_55 : MemoryAs s55 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame55 (by decide) mem_candidate_vto_copy_6
  obtain ⟨s56, trace56, frame56, words56⟩ := phase56 primitive b fit s55 words55
  have keep_candidate_vbmm_1_56 : MemoryAs s56 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame56 (by decide) keep_candidate_vbmm_1_55
  have keep_candidate_vcat_2_56 : MemoryAs s56 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame56 (by decide) keep_candidate_vcat_2_55
  have keep_candidate_vcat_3_56 : MemoryAs s56 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame56 (by decide) keep_candidate_vcat_3_55
  have keep_candidate_vto_copy_6_56 : MemoryAs s56 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame56 (by decide) keep_candidate_vto_copy_6_55
  obtain ⟨s57, trace57, frame57, words57⟩ := phase57 primitive b fit s56
  have keep_candidate_vbmm_1_57 : MemoryAs s57 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame57 (by decide) keep_candidate_vbmm_1_56
  have keep_candidate_vcat_2_57 : MemoryAs s57 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame57 (by decide) keep_candidate_vcat_2_56
  have keep_candidate_vcat_3_57 : MemoryAs s57 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame57 (by decide) keep_candidate_vcat_3_56
  have keep_candidate_vto_copy_6_57 : MemoryAs s57 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame57 (by decide) keep_candidate_vto_copy_6_56
  have keep_candidate_vmul_19_57 : MemoryAs s57 "candidate_vmul_19" 131072 (fun a=>fp positiveInfinity) :=
    memory_preserve frame57 (by decide) words56
  obtain ⟨s58, trace58, frame58, words58⟩ := phase58 primitive b fit s57 words57
  have keep_candidate_vbmm_1_58 : MemoryAs s58 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame58 (by decide) keep_candidate_vbmm_1_57
  have keep_candidate_vcat_2_58 : MemoryAs s58 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame58 (by decide) keep_candidate_vcat_2_57
  have keep_candidate_vcat_3_58 : MemoryAs s58 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame58 (by decide) keep_candidate_vcat_3_57
  have keep_candidate_vto_copy_6_58 : MemoryAs s58 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame58 (by decide) keep_candidate_vto_copy_6_57
  have keep_candidate_vmul_19_58 : MemoryAs s58 "candidate_vmul_19" 131072 (fun a=>fp positiveInfinity) :=
    memory_preserve frame58 (by decide) keep_candidate_vmul_19_57
  obtain ⟨s59, trace59, frame59, words59⟩ := phase59 primitive b fit s58 words58
  have keep_candidate_vbmm_1_59 : MemoryAs s59 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame59 (by decide) keep_candidate_vbmm_1_58
  have keep_candidate_vcat_2_59 : MemoryAs s59 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame59 (by decide) keep_candidate_vcat_2_58
  have keep_candidate_vcat_3_59 : MemoryAs s59 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame59 (by decide) keep_candidate_vcat_3_58
  have keep_candidate_vto_copy_6_59 : MemoryAs s59 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame59 (by decide) keep_candidate_vto_copy_6_58
  have keep_candidate_vmul_19_59 : MemoryAs s59 "candidate_vmul_19" 131072 (fun a=>fp positiveInfinity) :=
    memory_preserve frame59 (by decide) keep_candidate_vmul_19_58
  obtain ⟨s60, trace60, frame60, words60⟩ := phase60 primitive b fit s59 words59 keep_candidate_vmul_19_59
  have keep_candidate_vbmm_1_60 : MemoryAs s60 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame60 (by decide) keep_candidate_vbmm_1_59
  have keep_candidate_vcat_2_60 : MemoryAs s60 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame60 (by decide) keep_candidate_vcat_2_59
  have keep_candidate_vcat_3_60 : MemoryAs s60 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame60 (by decide) keep_candidate_vcat_3_59
  have keep_candidate_vto_copy_6_60 : MemoryAs s60 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame60 (by decide) keep_candidate_vto_copy_6_59
  obtain ⟨s61, trace61, frame61, words61⟩ := phase61 rest b fit s60 words60
  have keep_candidate_vbmm_1_61 : MemoryAs s61 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame61 (by decide) keep_candidate_vbmm_1_60
  have keep_candidate_vcat_2_61 : MemoryAs s61 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame61 (by decide) keep_candidate_vcat_2_60
  have keep_candidate_vcat_3_61 : MemoryAs s61 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame61 (by decide) keep_candidate_vcat_3_60
  have keep_candidate_vto_copy_6_61 : MemoryAs s61 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame61 (by decide) keep_candidate_vto_copy_6_60
  obtain ⟨s62, trace62, frame62, words62⟩ := phase62 primitive b fit s61 words61
  have keep_candidate_vbmm_1_62 : MemoryAs s62 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame62 (by decide) keep_candidate_vbmm_1_61
  have keep_candidate_vcat_2_62 : MemoryAs s62 "candidate_vcat_2" 393216 (fun a=>bf (witnessHead Bool.true (decide (a%192=0)))) :=
    memory_preserve frame62 (by decide) keep_candidate_vcat_2_61
  have keep_candidate_vcat_3_62 : MemoryAs s62 "candidate_vcat_3" 393216 (fun a=>bf (witnessHead Bool.false (decide (a%192=0)))) :=
    memory_preserve frame62 (by decide) keep_candidate_vcat_3_61
  have keep_candidate_vto_copy_6_62 : MemoryAs s62 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame62 (by decide) keep_candidate_vto_copy_6_61
  exact ⟨s62,trace55.concat (trace56.concat (trace57.concat (trace58.concat (trace59.concat (trace60.concat (trace61.concat (trace62))))))),keep_candidate_vbmm_1_62,keep_candidate_vcat_2_62,keep_candidate_vcat_3_62,words62,keep_candidate_vto_copy_6_62⟩

#axiomsClean candidate_chunk6

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
