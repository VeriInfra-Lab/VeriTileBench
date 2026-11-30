import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Logits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Probabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Values
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.OverflowAttention.Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate68ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate69ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate70ScoreWords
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

attribute [local irreducible] runCandidate67 model ComputeKernel.surfaceBody in
private theorem phase67_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vbmm_4" 131072 (fun _ => fp positiveInfinity)) :
    ∃ t, Trace (model M) b (widthCandidate67 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_20" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_20" rows (fun a=>fp positiveInfinity) := by
  let t := runCandidate67 M rows s
  have cap : rows ≤ b "candidate_vmul_20" := rowsFit.trans (fit "candidate_vmul_20" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate67 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate67 M rows s b (fit "candidate_vbmm_4" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate67 M rows s, stageWordsCandidate67 M rows s rowsFit input0⟩

private theorem phase67 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_4" 131072 (fun _ => fp positiveInfinity)) :
    ∃ t, Trace (model M) b candidate67.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_20" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp positiveInfinity) := by
  obtain ⟨t, ran, frame, words⟩ := phase67_at M b fit s 131072 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate67_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate68 model ComputeKernel.surfaceBody in
private theorem phase68_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128)
 :
    ∃ t, Trace (model M) b (widthCandidate68 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vadd_7" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vadd_7" rows (fun a=>signed ((a : Int)+128)) := by
  let t := runCandidate68 M rows s
  have cap : rows ≤ b "candidate_vadd_7" := rowsFit.trans (fit "candidate_vadd_7" 128 (by decide))
  have ran : Trace (model M) b (widthCandidate68 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate68 M rows s b  rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate68 M rows s, stageWordsCandidate68 M rows s rowsFit ⟩

private theorem phase68 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
 :
    ∃ t, Trace (model M) b candidate68.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vadd_7" ∨ 128 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128)) := by
  obtain ⟨t, ran, frame, words⟩ := phase68_at M b fit s 128 (Nat.le_refl _)
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate68_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate69 model ComputeKernel.surfaceBody in
private theorem phase69_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 128)
    (input0 : MemoryAs s "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model M) b (widthCandidate69 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsub_3" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vsub_3" rows (fun a=>signed (a : Int)) := by
  let t := runCandidate69 M rows s
  have cap : rows ≤ b "candidate_vsub_3" := rowsFit.trans (fit "candidate_vsub_3" 128 (by decide))
  have ran : Trace (model M) b (widthCandidate69 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate69 M rows s b (fit "candidate_vadd_7" 128 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate69 M rows s, stageWordsCandidate69 M rows s rowsFit input0⟩

private theorem phase69 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vadd_7" 128 (fun a=>signed ((a : Int)+128))) :
    ∃ t, Trace (model M) b candidate69.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsub_3" ∨ 128 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vsub_3" 128 (fun a=>signed (a : Int)) := by
  obtain ⟨t, ran, frame, words⟩ := phase69_at M b fit s 128 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate69_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate70 model ComputeKernel.surfaceBody in
private theorem phase70_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 16384)
    (input0 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model M) b (widthCandidate70 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vgt_1" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vgt_1" rows (fun a=>predicate (causalOff a)) := by
  let t := runCandidate70 M rows s
  have cap : rows ≤ b "candidate_vgt_1" := rowsFit.trans (fit "candidate_vgt_1" 16384 (by decide))
  have ran : Trace (model M) b (widthCandidate70 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate70 M rows s b (fit "candidate_vsub_3" 128 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate70 M rows s, stageWordsCandidate70 M rows s rowsFit input0⟩

private theorem phase70 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vsub_3" 128 (fun a=>signed (a : Int))) :
    ∃ t, Trace (model M) b candidate70.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vgt_1" ∨ 16384 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)) := by
  obtain ⟨t, ran, frame, words⟩ := phase70_at M b fit s 16384 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate70_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate71 model ComputeKernel.surfaceBody in
private theorem phase71_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (input1 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp positiveInfinity)) :
    ∃ t, Trace (model M) b (widthCandidate71 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_3" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_3" rows (fun a=>fp (overflowLogit a)) := by
  let t := runCandidate71 M rows s
  have cap : rows ≤ b "candidate_vmasked_fill_3" := rowsFit.trans (fit "candidate_vmasked_fill_3" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate71 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate71 M rows s b (fit "candidate_vgt_1" 16384 (by decide)) (fit "candidate_vmul_20" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate71 M rows s, stageWordsCandidate71 M rows s rowsFit input0 input1⟩

private theorem phase71 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (input1 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp positiveInfinity)) :
    ∃ t, Trace (model M) b candidate71.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_3" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun a=>fp (overflowLogit a)) := by
  obtain ⟨t, ran, frame, words⟩ := phase71_at M b fit s 131072 (Nat.le_refl _) input0 input1
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate71_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate72 model ComputeKernel.surfaceBody in
private theorem phase72_at (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a=>fp (overflowLogit a))) :
    ∃ t, Trace (model (witnessRest rest)) b (widthCandidate72 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsoftmax_1" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      (∀ (g : Fin 8) (j : Fin 128), g.val * 16384 + j.val < rows →
        t.mem "candidate_vsoftmax_1" (g.val * 16384 + j.val) = fp (overflowProbability j)) := by
  let t := runCandidate72 (witnessRest rest) rows s
  have cap : rows ≤ b "candidate_vsoftmax_1" := rowsFit.trans (fit "candidate_vsoftmax_1" 131072 (by decide))
  have ran : Trace (model (witnessRest rest)) b (widthCandidate72 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate72 (witnessRest rest) rows s b (fit "candidate_vmasked_fill_3" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate72 (witnessRest rest) rows s, stageWordsCandidate72 rest rows s input0⟩

private theorem phase72 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun a=>fp (overflowLogit a))) :
    ∃ t, Trace (model (witnessRest rest)) b candidate72.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vsoftmax_1" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      FirstHeadRows t "candidate_vsoftmax_1" 8 (fun j=>fp (overflowProbability j)) := by
  obtain ⟨t, ran, frame, words⟩ := phase72_at rest b fit s 131072 (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model (witnessRest rest)) b code.surfaceBody s t)
    widthCandidate72_exact) ran
  refine ⟨t, correct, frame, ?_⟩
  intro g j
  exact words g j (by have hg := g.isLt; have hj := j.isLt; omega)

attribute [local irreducible] runCandidate73 model ComputeKernel.surfaceBody in
private theorem phase73_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072) (complete : 131072 ≤ rows)
    (input0 : FirstHeadRows s "candidate_vsoftmax_1" 8 (fun j=>fp (overflowProbability j))) :
    ∃ t, Trace (model M) b (widthCandidate73 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_25" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      FirstHeadRows t "candidate_vto_copy_25" 8 (fun j=>bf (overflowWeight j)) := by
  let t := runCandidate73 M rows s
  have cap : rows ≤ b "candidate_vto_copy_25" := rowsFit.trans (fit "candidate_vto_copy_25" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate73 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate73 M rows s b (fit "candidate_vsoftmax_1" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate73 M rows s, stageWordsCandidate73 M rows s complete input0⟩

private theorem phase73 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : FirstHeadRows s "candidate_vsoftmax_1" 8 (fun j=>fp (overflowProbability j))) :
    ∃ t, Trace (model M) b candidate73.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_25" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      FirstHeadRows t "candidate_vto_copy_25" 8 (fun j=>bf (overflowWeight j)) := by
  obtain ⟨t, ran, frame, words⟩ := phase73_at M b fit s 131072 (Nat.le_refl _) (Nat.le_refl _) input0
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate73_exact) ran
  exact ⟨t, correct, frame, words⟩


theorem candidate_chunk8 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (mem_candidate_vbmm_1 : MemoryAs s "candidate_vbmm_1" 262144 (fun a=>bf plus16))
    (mem_candidate_vbmm_3 : FirstHeadRows s "candidate_vbmm_3" 8 (fun _=>bf nan16))
    (mem_candidate_vbmm_4 : MemoryAs s "candidate_vbmm_4" 131072 (fun _=>fp positiveInfinity))
    (mem_candidate_vto_copy_6 : MemoryAs s "candidate_vto_copy_6" 524288 (fun i => bf plus16)) :
    ∃ t, Trace (model (witnessRest rest)) b
      (candidate67.surfaceBody ++
      candidate68.surfaceBody ++
      candidate69.surfaceBody ++
      candidate70.surfaceBody ++
      candidate71.surfaceBody ++
      candidate72.surfaceBody ++
      candidate73.surfaceBody ++
      candidate74.surfaceBody) s t ∧
      FirstHeadRows t "candidate_vbmm_3" 8 (fun _=>bf nan16) ∧
      MemoryAs t "candidate_vto_copy_6" 524288 (fun i => bf plus16) := by
  let primitive := witnessRest rest
  obtain ⟨s67, trace67, frame67, words67⟩ := phase67 primitive b fit s mem_candidate_vbmm_4
  have keep_candidate_vbmm_1_67 : MemoryAs s67 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame67 (by decide) mem_candidate_vbmm_1
  have keep_candidate_vbmm_3_67 : FirstHeadRows s67 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame67 (by decide) mem_candidate_vbmm_3
  have keep_candidate_vto_copy_6_67 : MemoryAs s67 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame67 (by decide) mem_candidate_vto_copy_6
  obtain ⟨s68, trace68, frame68, words68⟩ := phase68 primitive b fit s67
  have keep_candidate_vbmm_1_68 : MemoryAs s68 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame68 (by decide) keep_candidate_vbmm_1_67
  have keep_candidate_vbmm_3_68 : FirstHeadRows s68 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame68 (by decide) keep_candidate_vbmm_3_67
  have keep_candidate_vto_copy_6_68 : MemoryAs s68 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame68 (by decide) keep_candidate_vto_copy_6_67
  have keep_candidate_vmul_20_68 : MemoryAs s68 "candidate_vmul_20" 131072 (fun a=>fp positiveInfinity) :=
    memory_preserve frame68 (by decide) words67
  obtain ⟨s69, trace69, frame69, words69⟩ := phase69 primitive b fit s68 words68
  have keep_candidate_vbmm_1_69 : MemoryAs s69 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame69 (by decide) keep_candidate_vbmm_1_68
  have keep_candidate_vbmm_3_69 : FirstHeadRows s69 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame69 (by decide) keep_candidate_vbmm_3_68
  have keep_candidate_vto_copy_6_69 : MemoryAs s69 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame69 (by decide) keep_candidate_vto_copy_6_68
  have keep_candidate_vmul_20_69 : MemoryAs s69 "candidate_vmul_20" 131072 (fun a=>fp positiveInfinity) :=
    memory_preserve frame69 (by decide) keep_candidate_vmul_20_68
  obtain ⟨s70, trace70, frame70, words70⟩ := phase70 primitive b fit s69 words69
  have keep_candidate_vbmm_1_70 : MemoryAs s70 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame70 (by decide) keep_candidate_vbmm_1_69
  have keep_candidate_vbmm_3_70 : FirstHeadRows s70 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame70 (by decide) keep_candidate_vbmm_3_69
  have keep_candidate_vto_copy_6_70 : MemoryAs s70 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame70 (by decide) keep_candidate_vto_copy_6_69
  have keep_candidate_vmul_20_70 : MemoryAs s70 "candidate_vmul_20" 131072 (fun a=>fp positiveInfinity) :=
    memory_preserve frame70 (by decide) keep_candidate_vmul_20_69
  obtain ⟨s71, trace71, frame71, words71⟩ := phase71 primitive b fit s70 words70 keep_candidate_vmul_20_70
  have keep_candidate_vbmm_1_71 : MemoryAs s71 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame71 (by decide) keep_candidate_vbmm_1_70
  have keep_candidate_vbmm_3_71 : FirstHeadRows s71 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame71 (by decide) keep_candidate_vbmm_3_70
  have keep_candidate_vto_copy_6_71 : MemoryAs s71 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame71 (by decide) keep_candidate_vto_copy_6_70
  obtain ⟨s72, trace72, frame72, words72⟩ := phase72 rest b fit s71 words71
  have keep_candidate_vbmm_1_72 : MemoryAs s72 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame72 (by decide) keep_candidate_vbmm_1_71
  have keep_candidate_vbmm_3_72 : FirstHeadRows s72 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame72 (by decide) keep_candidate_vbmm_3_71
  have keep_candidate_vto_copy_6_72 : MemoryAs s72 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame72 (by decide) keep_candidate_vto_copy_6_71
  obtain ⟨s73, trace73, frame73, words73⟩ := phase73 primitive b fit s72 words72
  have keep_candidate_vbmm_1_73 : MemoryAs s73 "candidate_vbmm_1" 262144 (fun a=>bf plus16) :=
    memory_preserve frame73 (by decide) keep_candidate_vbmm_1_72
  have keep_candidate_vbmm_3_73 : FirstHeadRows s73 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame73 (by decide) keep_candidate_vbmm_3_72
  have keep_candidate_vto_copy_6_73 : MemoryAs s73 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame73 (by decide) keep_candidate_vto_copy_6_72
  obtain ⟨s74, trace74, frame74, words74⟩ := runOutputCandidate74 primitive b s73 words73 keep_candidate_vbmm_1_73 (fit "candidate_vto_copy_25" 131072 (by decide)) (fit "candidate_vbmm_1" 262144 (by decide)) (fit "candidate_vbmm_5" 131072 (by decide))
  have keep_candidate_vbmm_3_74 : FirstHeadRows s74 "candidate_vbmm_3" 8 (fun _=>bf nan16) :=
    heads_preserve frame74 (by decide) keep_candidate_vbmm_3_73
  have keep_candidate_vto_copy_6_74 : MemoryAs s74 "candidate_vto_copy_6" 524288 (fun i => bf plus16) :=
    memory_preserve frame74 (by decide) keep_candidate_vto_copy_6_73
  exact ⟨s74,trace67.concat (trace68.concat (trace69.concat (trace70.concat (trace71.concat (trace72.concat (trace73.concat (trace74))))))),keep_candidate_vbmm_3_74,keep_candidate_vto_copy_6_74⟩

#axiomsClean candidate_chunk8

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.OverflowAttention
