import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate49MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate50MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate51HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate52HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate53HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate54HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate55ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate56ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate57ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate58ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate59ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate60ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate61SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate62OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate63OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate64HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate65HeadConcat
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate66ScoreLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate67ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate68ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate69ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate70ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate71ScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate72SoftmaxWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate73OutputCopy
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Candidate74OutputStep
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseKeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceFirstAttention.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSecondAttention.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceLogits
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds arithmetic
open local_mla_fa4_absorb_fwd.ProjectionPrelude (region)
open local_mla_fa4_absorb_sink_dsink.CandidateKeyValue
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

attribute [local irreducible] runCandidate51 model ComputeKernel.surfaceBody in
private theorem phase51_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vmm_1" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (input2 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (rows : Nat) (rowsFit : rows ≤ 393216) :
    ∃ t, Trace (model M) b (widthCandidate51 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_2" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_2" rows (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))) := by
  let t := runCandidate51 M rows s
  have out : rows ≤ b "candidate_vcat_2" := rowsFit.trans (fit "candidate_vcat_2" 393216 (by decide))
  have ran : Trace (model M) b (widthCandidate51 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate51 M rows s b (fit "candidate_vmm_1" 393216 (by decide)) (fit "candidate_vcat" 131072 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate51 M rows s, stageWordsCandidate51 M rows s rowsFit input1 input2⟩

private theorem phase51 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vmm_1" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (input2 : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) b candidate51.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_2" ∨ 393216 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase51_at M b fit s input1 input2 393216 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate51_exact) ran, frame, words⟩

#axiomsClean phase51

attribute [local irreducible] runCandidate52 model ComputeKernel.surfaceBody in
private theorem phase52_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vbmm" 262144 (fun a => bf (headLane Bool.false (decide (a % 128 = 0)))))
    (input2 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16))
    (rows : Nat) (rowsFit : rows ≤ 393216) :
    ∃ t, Trace (model M) b (widthCandidate52 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_3" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_3" rows (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) := by
  let t := runCandidate52 M rows s
  have out : rows ≤ b "candidate_vcat_3" := rowsFit.trans (fit "candidate_vcat_3" 393216 (by decide))
  have ran : Trace (model M) b (widthCandidate52 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate52 M rows s b (fit "candidate_vbmm" 262144 (by decide)) (fit "candidate_vcat_1" 16384 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate52 M rows s, stageWordsCandidate52 M rows s rowsFit input1 input2⟩

private theorem phase52 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vbmm" 262144 (fun a => bf (headLane Bool.false (decide (a % 128 = 0)))))
    (input2 : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) b candidate52.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vcat_3" ∨ 393216 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase52_at M b fit s input1 input2 393216 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate52_exact) ran, frame, words⟩

#axiomsClean phase52

attribute [local irreducible] runCandidate53 model ComputeKernel.surfaceBody in
private theorem phase53_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0)))))
    (rows : Nat) (rowsFit : rows ≤ 196608) :
    ∃ t, Trace (model M) b (widthCandidate53 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_20" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_20" rows (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) := by
  let t := runCandidate53 M rows s
  have out : rows ≤ b "candidate_vto_copy_20" := rowsFit.trans (fit "candidate_vto_copy_20" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate53 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate53 M rows s b (fit "candidate_vcat_2" 393216 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate53 M rows s, stageWordsCandidate53 M rows s rowsFit input1⟩

private theorem phase53 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate53.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_20" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_20" 196608 (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase53_at M b fit s input1 196608 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate53_exact) ran, frame, words⟩

#axiomsClean phase53

attribute [local irreducible] runCandidate54 model ComputeKernel.surfaceBody in
private theorem phase54_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0)))))
    (rows : Nat) (rowsFit : rows ≤ 196608) :
    ∃ t, Trace (model M) b (widthCandidate54 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_21" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_21" rows (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) := by
  let t := runCandidate54 M rows s
  have out : rows ≤ b "candidate_vto_copy_21" := rowsFit.trans (fit "candidate_vto_copy_21" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate54 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate54 M rows s b (fit "candidate_vcat_3" 393216 (by decide)) rowsFit out⟩
  exact ⟨t.val, ran, frameCandidate54 M rows s, stageWordsCandidate54 M rows s rowsFit input1⟩

private theorem phase54 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input1 : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate54.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_21" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_21" 196608 (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase54_at M b fit s input1 196608 (Nat.le_refl _)
  exact ⟨t, Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate54_exact) ran, frame, words⟩

#axiomsClean phase54

attribute [local irreducible] runCandidate56 model ComputeKernel.surfaceBody in
private theorem phase56_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vbmm_2" 131072 (fun a=>fp scoreWord)) :
    ∃ t, Trace (model M) b (widthCandidate56 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_19" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_19" rows (fun a=>fp scaledScore) := by
  let t := runCandidate56 M rows s
  have cap : rows ≤ b "candidate_vmul_19" := rowsFit.trans (fit "candidate_vmul_19" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate56 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate56 M rows s b (fit "candidate_vbmm_2" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate56 M rows s, stageWordsCandidate56 M rows s rowsFit input0⟩

private theorem phase56 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_2" 131072 (fun a=>fp scoreWord)) :
    ∃ t, Trace (model M) b candidate56.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_19" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_19" 131072 (fun a=>fp scaledScore) := by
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
    (input1 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model M) b (widthCandidate60 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_2" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_2" rows (fun a=>fp (newCausalWord a)) := by
  let t := runCandidate60 M rows s
  have cap : rows ≤ b "candidate_vmasked_fill_2" := rowsFit.trans (fit "candidate_vmasked_fill_2" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate60 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate60 M rows s b (fit "candidate_vgt" 16384 (by decide)) (fit "candidate_vmul_19" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate60 M rows s, stageWordsCandidate60 M rows s rowsFit input0 input1⟩

private theorem phase60 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt" 16384 (fun a=>predicate (causalOff a)))
    (input1 : MemoryAs s "candidate_vmul_19" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model M) b candidate60.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_2" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun a=>fp (newCausalWord a)) := by
  obtain ⟨t, ran, frame, words⟩ := phase60_at M b fit s 131072 (Nat.le_refl _) input0 input1
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate60_exact) ran
  exact ⟨t, correct, frame, words⟩

attribute [local irreducible] runCandidate64 model ComputeKernel.surfaceBody in
private theorem phase64_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (input : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b (widthCandidate64 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_23" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_23" rows (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) := by
  let output := runCandidate64 M rows s
  have cap : rows ≤ b "candidate_vto_copy_23" :=
    rowsFit.trans (fit "candidate_vto_copy_23" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate64 rows).surfaceBody s output.val :=
    ⟨output.property, safeCandidate64 M rows s b (fit "candidate_vcat_2" 393216 (by decide)) rowsFit cap⟩
  exact ⟨output.val, ran, frameCandidate64 M rows s, stageWordsCandidate64 M rows s rowsFit input⟩

private theorem phase64 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (input : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate64.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_23" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_23" 196608 (fun a => fp (headLane32 Bool.true (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase64_at M b fit s 196608 (Nat.le_refl _) input
  have exactRun := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate64_exact) ran
  exact ⟨t, exactRun, frame, words⟩

attribute [local irreducible] runCandidate65 model ComputeKernel.surfaceBody in
private theorem phase65_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 196608)
    (input : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b (widthCandidate65 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_24" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_24" rows (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) := by
  let output := runCandidate65 M rows s
  have cap : rows ≤ b "candidate_vto_copy_24" :=
    rowsFit.trans (fit "candidate_vto_copy_24" 196608 (by decide))
  have ran : Trace (model M) b (widthCandidate65 rows).surfaceBody s output.val :=
    ⟨output.property, safeCandidate65 M rows s b (fit "candidate_vcat_3" 393216 (by decide)) rowsFit cap⟩
  exact ⟨output.val, ran, frameCandidate65 M rows s, stageWordsCandidate65 M rows s rowsFit input⟩

private theorem phase65 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (input : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))) :
    ∃ t, Trace (model M) b candidate65.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vto_copy_24" ∨ 196608 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vto_copy_24" 196608 (fun a => fp (headLane32 Bool.false (decide (a % 192 = 0)))) := by
  obtain ⟨t, ran, frame, words⟩ := phase65_at M b fit s 196608 (Nat.le_refl _) input
  have exactRun := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate65_exact) ran
  exact ⟨t, exactRun, frame, words⟩

attribute [local irreducible] runCandidate67 model ComputeKernel.surfaceBody in
private theorem phase67_at (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072)
    (input0 : MemoryAs s "candidate_vbmm_4" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (model M) b (widthCandidate67 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_20" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_20" rows (fun a=>fp scaledScore) := by
  let t := runCandidate67 M rows s
  have cap : rows ≤ b "candidate_vmul_20" := rowsFit.trans (fit "candidate_vmul_20" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate67 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate67 M rows s b (fit "candidate_vbmm_4" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate67 M rows s, stageWordsCandidate67 M rows s rowsFit input0⟩

private theorem phase67 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vbmm_4" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (model M) b candidate67.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmul_20" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmul_20" 131072 (fun a=>fp scaledScore) := by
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
    (input1 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model M) b (widthCandidate71 rows).surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_3" ∨ rows ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_3" rows (fun a=>fp (newCausalWord a)) := by
  let t := runCandidate71 M rows s
  have cap : rows ≤ b "candidate_vmasked_fill_3" := rowsFit.trans (fit "candidate_vmasked_fill_3" 131072 (by decide))
  have ran : Trace (model M) b (widthCandidate71 rows).surfaceBody s t.val :=
    ⟨t.property, safeCandidate71 M rows s b (fit "candidate_vgt_1" 16384 (by decide)) (fit "candidate_vmul_20" 131072 (by decide)) rowsFit cap⟩
  exact ⟨t.val, ran, frameCandidate71 M rows s, stageWordsCandidate71 M rows s rowsFit input0 input1⟩

private theorem phase71 (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (input0 : MemoryAs s "candidate_vgt_1" 16384 (fun a=>predicate (causalOff a)))
    (input1 : MemoryAs s "candidate_vmul_20" 131072 (fun a=>fp scaledScore)) :
    ∃ t, Trace (model M) b candidate71.surfaceBody s t ∧
      (∀ (r : RegionName) (i : Nat), r ≠ "candidate_vmasked_fill_3" ∨ 131072 ≤ i → t.mem r i = s.mem r i) ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun a=>fp (newCausalWord a)) := by
  obtain ⟨t, ran, frame, words⟩ := phase71_at M b fit s 131072 (Nat.le_refl _) input0 input1
  have correct := Eq.mp (congrArg (fun code : ComputeKernel => Trace (model M) b code.surfaceBody s t)
    widthCandidate71_exact) ran
  exact ⟨t, correct, frame, words⟩

private abbrev donor := ReferenceFirstAttention.donorBody
private abbrev donorSlice (offset count : Nat) := ReferenceFirstAttention.slice donor offset count

private theorem firstLayout :
    candidate51.surfaceBody ++ (candidate52.surfaceBody ++ (candidate53.surfaceBody ++
      (candidate54.surfaceBody ++ (candidate55.surfaceBody ++ (candidate56.surfaceBody ++
      (candidate57.surfaceBody ++ (candidate58.surfaceBody ++ (candidate59.surfaceBody ++
      candidate60.surfaceBody)))))))) = donorSlice 264 46 := rfl

private theorem secondLayout :
    candidate64.surfaceBody ++ (candidate65.surfaceBody ++ (candidate66.surfaceBody ++
      (candidate67.surfaceBody ++ (candidate68.surfaceBody ++ (candidate69.surfaceBody ++
      (candidate70.surfaceBody ++ candidate71.surfaceBody)))))) = donorSlice 330 36 := rfl

structure Heads (scratch : String) (s : State Word) : Prop where
  query : MemoryAs s (region scratch "vcat_2") 393216
    (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s (region scratch "vcat_3") 393216
    (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))


abbrev WideQuery (s : State Word) (r : RegionName) :=
  MemoryAs s r 196608 (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))

private theorem firstWords (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (qrot : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (key : MemoryAs s "candidate_vbmm" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))))
    (krot : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (model M) b (donorSlice 264 46) s t ∧ Heads "candidate_" t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) ∧
      WideQuery t "candidate_vto_copy_20" := by
  obtain ⟨a, p51, f51, q⟩ := phase51 M b fit s query qrot
  obtain ⟨c, p52, f52, k⟩ := phase52 M b fit a
    (memory_preserve f51 (by decide) key) (memory_preserve f51 (by decide) krot)
  have query52 := memory_preserve f52 (by decide : ("candidate_vcat_2" : RegionName) ≠ "candidate_vcat_3") q
  obtain ⟨d, p53, f53, qw⟩ := phase53 M b fit c query52
  obtain ⟨e, p54, f54, kw⟩ := phase54 M b fit d (memory_preserve f53 (by decide) k)
  obtain ⟨f, p55, _, raw⟩ := runScoreCandidate55 M b e (memory_preserve f54 (by decide) qw) kw
    (fit "candidate_vto_copy_20" 196608 (by decide)) (fit "candidate_vto_copy_21" 196608 (by decide))
    (fit "candidate_vbmm_2" 131072 (by decide))
  obtain ⟨g, p56, _, scaled⟩ := phase56 M b fit f raw
  obtain ⟨h, p57, f57, positions⟩ := phase57 M b fit g
  obtain ⟨i, p58, f58, difference⟩ := phase58 M b fit h positions
  obtain ⟨j, p59, f59, predicate⟩ := phase59 M b fit i difference
  have scaled' := memory_preserve f59 (by decide)
    (memory_preserve f58 (by decide) (memory_preserve f57 (by decide) scaled))
  obtain ⟨t, p60, _, logits⟩ := phase60 M b fit j predicate scaled'
  have suffix := p53.concat (p54.concat (p55.concat (p56.concat
    (p57.concat (p58.concat (p59.concat p60))))))
  have keepQuery := preserved (model M) "candidate_vcat_2"
  have keepKey := preserved (model M) "candidate_vcat_3"
  have queryFrame : ∀ i, t.mem "candidate_vcat_2" i = c.mem "candidate_vcat_2" i :=
    fun i => keepQuery i _ (by decide +kernel) c t suffix.ran
  have keyFrame : ∀ i, t.mem "candidate_vcat_3" i = c.mem "candidate_vcat_3" i :=
    fun i => keepKey i _ (by decide +kernel) c t suffix.ran
  have afterQuery := p54.concat (p55.concat (p56.concat
    (p57.concat (p58.concat (p59.concat p60)))))
  have wide : WideQuery t "candidate_vto_copy_20" :=
    fun i hi => (preserved (model M) "candidate_vto_copy_20" i _
      (by decide +kernel) d t afterQuery.ran).trans (qw i hi)
  exact ⟨t, pin (p51.concat (p52.concat suffix)) firstLayout,
    ⟨fun i hi => (queryFrame i).trans (query52 i hi), fun i hi => (keyFrame i).trans (k i hi)⟩, logits, wide⟩

private theorem secondWords (M : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s : State Word)
    (heads : Heads "candidate_" s) :
    ∃ t, Trace (model M) b (donorSlice 330 36) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) ∧
      WideQuery t "candidate_vto_copy_23" := by
  obtain ⟨a, p64, f64, qw⟩ := phase64 M b fit s heads.query
  obtain ⟨c, p65, f65, kw⟩ := phase65 M b fit a (memory_preserve f64 (by decide) heads.key)
  obtain ⟨d, p66, _, raw⟩ := runScoreCandidate66 M b c (memory_preserve f65 (by decide) qw) kw
    (fit "candidate_vto_copy_23" 196608 (by decide)) (fit "candidate_vto_copy_24" 196608 (by decide))
    (fit "candidate_vbmm_4" 131072 (by decide))
  obtain ⟨e, p67, _, scaled⟩ := phase67 M b fit d raw
  obtain ⟨f, p68, f68, positions⟩ := phase68 M b fit e
  obtain ⟨g, p69, f69, difference⟩ := phase69 M b fit f positions
  obtain ⟨h, p70, f70, predicate⟩ := phase70 M b fit g difference
  have scaled' := memory_preserve f70 (by decide)
    (memory_preserve f69 (by decide) (memory_preserve f68 (by decide) scaled))
  obtain ⟨t, p71, _, logits⟩ := phase71 M b fit h predicate scaled'
  have tail := p65.concat (p66.concat (p67.concat (p68.concat (p69.concat (p70.concat p71)))))
  have wide : WideQuery t "candidate_vto_copy_23" :=
    fun i hi => (preserved (model M) "candidate_vto_copy_23" i _
      (by decide +kernel) a t tail.ran).trans (qw i hi)
  exact ⟨t, pin (p64.concat tail) secondLayout, logits, wide⟩

attribute [local irreducible] relabel in
theorem first (M : Algebra Word) (s : State Word) (input : SparseKeyValue.Readback "" "vbmm" "vbmm_1" s) :
    ∃ t, Trace (model M) BufferBounds.bounds ((Kernels.original.surfaceBody.drop 264).take 46) s t ∧
      Heads "" t ∧ MemoryAs t "vmasked_fill_2" 131072 (fun i => fp (newCausalWord i)) ∧
      WideQuery t "vto_copy_21" := by
  let names := ReferenceFirstAttention.names
  have keyAt : MemoryAs s "vbmm" 262144 (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) := by
    intro i bound
    have reduced : i % 1024 % 128 = i % 128 := by omega
    simpa only [Key.outputWord, reduced] using input.key i bound
  obtain ⟨t, ran, data, logits, wide⟩ := firstWords M ReferenceFirstAttention.former witness_fits (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) input.query)
    (source_memory (names := names) (by decide +kernel) input.queryRotary)
    (source_memory (names := names) (by decide +kernel) keyAt)
    (source_memory (names := names) (by decide +kernel) input.keyRotary)
  exact ⟨relabel names t, ReferenceFirstAttention.Block.transport _ s t ran,
    ⟨target_memory (names := names) (by decide +kernel) data.query,
     target_memory (names := names) (by decide +kernel) data.key⟩,
    target_memory (names := names) (by decide +kernel) logits,
    target_memory (names := names) (by decide +kernel) wide⟩

attribute [local irreducible] relabel in
theorem second (M : Algebra Word) (s : State Word) (heads : Heads "" s) :
    ∃ t, Trace (model M) BufferBounds.bounds ((Kernels.original.surfaceBody.drop 326).take 36) s t ∧
      MemoryAs t "vmasked_fill_3" 131072 (fun i => fp (newCausalWord i)) ∧
      WideQuery t "vto_copy_24" := by
  let names := ReferenceSecondAttention.names
  obtain ⟨t, ran, data, wide⟩ := secondWords M ReferenceSecondAttention.former witness_fits (relabel names.symm s)
    ⟨source_memory (names := names) (by decide +kernel) heads.query,
     source_memory (names := names) (by decide +kernel) heads.key⟩
  exact ⟨relabel names t, ReferenceSecondAttention.Block.transport _ s t ran,
    target_memory (names := names) (by decide +kernel) data,
    target_memory (names := names) (by decide +kernel) wide⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceLogits
