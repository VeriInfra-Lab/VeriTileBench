import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateSoftmaxAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceIndex)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (countWord)
open local_mla_fa4_absorb_varlen_dx
open CandidateScoreWiden (Segment width)
open CandidateWideScore (area)
open ScoreNormalization
open CandidateProbabilities (pPort)

noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def offset : Segment → Nat
  | .last => 515
  | .middle => 567
  | .first => 629

def input : Segment → RegionName
  | .last => "candidate_vto_copy_32"
  | .middle => "candidate_vto_copy_34"
  | .first => "candidate_vto_copy_36"

def output : Segment → RegionName
  | .last => "candidate_vsoftmax_backward_data"
  | .middle => "candidate_vsoftmax_backward_data_1"
  | .first => "candidate_vsoftmax_backward_data_2"

private def names : Segment → Renaming
  | .last => ⟨Equiv.refl _, Equiv.refl _⟩
  | .middle => ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence
      [("r100_z","r110_z"),("r110_z","r100_z"),("r100_lane","r110_lane"),("r110_lane","r100_lane"),
        ("r100_row_values","r110_row_values"),("r110_row_values","r100_row_values"),
        ("r100_row_grad","r110_row_grad"),("r110_row_grad","r100_row_grad"),("r100_weighted","r110_weighted"),("r110_weighted","r100_weighted"),
        ("r100_dot_grad","r110_dot_grad"),("r110_dot_grad","r100_dot_grad"),("r100_value","r110_value"),("r110_value","r100_value")]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), Equiv.refl _⟩
  | .first => ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence
      [("r100_z","r122_z"),("r122_z","r100_z"),("r100_lane","r122_lane"),("r122_lane","r100_lane"),
        ("r100_row_values","r122_row_values"),("r122_row_values","r100_row_values"),
        ("r100_row_grad","r122_row_grad"),("r122_row_grad","r100_row_grad"),("r100_weighted","r122_weighted"),("r122_weighted","r100_weighted"),
        ("r100_dot_grad","r122_dot_grad"),("r122_dot_grad","r100_dot_grad"),("r100_value","r122_value"),("r122_value","r100_value")]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), Equiv.refl _⟩

private abbrev caps := WitnessInput.bounds
private abbrev machine (rest : Algebra Word) := backend (withBf16Add rest)
private abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (offset seg)).take 10

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let n := width seg
  let a := area seg
  let g := input seg
  let p := pPort seg
  let dst := output seg
  triton {
    r100_z = tl.arange($(rows))
    r100_lane = tl.arange($(n))
    r100_row_values = tl.load($(p) + ((((r100_z[:, None] / $(a)) % $(8)) * $(a)) + (((r100_z[:, None] / $(n)) % $(n)) * $(n)) + (r100_lane[None, :] % $(n))), dtype=tl.float32)
    r100_row_grad = tl.load($(g) + ((((r100_z[:, None] / $(a)) % $(8)) * $(a)) + (((r100_z[:, None] / $(n)) % $(n)) * $(n)) + (r100_lane[None, :] % $(n))), dtype=tl.float32)
    r100_weighted = r100_row_grad * r100_row_values
    r100_dot_grad = tl.sum(r100_weighted, axis=1)
    r100_value = (tl.load($(g) + ((((r100_z / $(a)) % $(8)) * $(a)) + (((r100_z / $(n)) % $(n)) * $(n)) + (r100_z % $(n))), dtype=tl.float32) - r100_dot_grad) * tl.load($(p) + ((((r100_z / $(a)) % $(8)) * $(a)) + (((r100_z / $(n)) % $(n)) * $(n)) + (r100_z % $(n))), dtype=tl.float32)
    r100_value = r100_value.to(tl.float32)
    r100_value = tl.broadcast_to(r100_value, [$(rows)])
    tl.store($(dst) + r100_z, r100_value)
  }

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * area seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code seg rows).surfaceBody s = some t} := by
  have hw : 0 < width seg := by cases seg <;> decide
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    hw, sum_fp32, sum_real, max_fp32, max_real, canonical_fp32_load]
  try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (g : 8 * area seg ≤ caps (input seg)) (p : 8 * area seg ≤ caps (pPort seg))
    (out : rows ≤ caps (output seg)) :
    Safety.traceSafeList (machine rest) caps (code seg rows).surfaceBody s := by
  have hw : 0 < width seg := by cases seg <;> decide
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    hw, sum_fp32, sum_real, max_fp32, max_real, canonical_fp32_load,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    try intro j
    first
    | exact i.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area] at * <;> omega) g
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area] at * <;> omega) p

private theorem table : ∀ (count : Fin 129) (active : Bool), 0 < count.val →
    FP.mul .ieeeValue zero32
      (FP.div .ieeeValue (if active then one32 else zero32) (countWord count.val)) = zero32 := by
  decide +kernel

private theorem probability_zero (seg : Segment) (i : Nat) :
    FP.mul .ieeeValue zero32 (Softmax.probabilityWord seg i) = zero32 := by
  let row := Softmax.row seg i
  let lane := Softmax.lane seg i
  have extent : width seg ≤ 128 := by cases seg <;> decide
  have count := (SegmentRowWords.active_bound row).trans extent
  let c : Fin 129 := ⟨SegmentRowWords.activeCount row, Nat.lt_succ_of_le count⟩
  simpa only [c, Softmax.probabilityWord, SegmentRowWords.probability, SegmentRowWords.weight, decide_eq_true_eq]
    using table c (decide (lane.val ≤ row.val)) (SegmentRowWords.active_pos row)

private def addr (seg : Segment) (i lane : Nat) : Nat :=
  i / area seg % 8 * area seg + i / width seg % width seg * width seg + lane % width seg

private theorem bound (seg : Segment) (i lane : Nat) : addr seg i lane < 8 * area seg := by
  cases seg <;> simp only [addr, width, area] <;> omega

private abbrev Grad (seg : Segment) (s : State Word) :=
  MemoryAs s (input seg) (8 * area seg) (fun _ => fp zero32)

private theorem derivative (seg : Segment) (s : State Word) (i : Nat)
    (g : Grad seg s)
    (p : MemoryAs s (pPort seg) (8 * area seg) (fun j => fp (Softmax.probabilityWord seg j))) :
    FP.mul .ieeeValue
      (FP.sub .ieeeValue ((s.mem (input seg) (addr seg i (i % width seg))).read .real).f32
        ((List.finRange (width seg)).foldl (fun acc lane => FP.add .ieeeValue acc
          (FP.mul .ieeeValue ((s.mem (input seg) (addr seg i lane.val)).read .real).f32
            ((s.mem (pPort seg) (addr seg i lane.val)).read .real).f32)) zero32))
      ((s.mem (pPort seg) (addr seg i (i % width seg))).read .real).f32 = zero32 := by
  let term (lane : Fin (width seg)) := FP.mul .ieeeValue
    ((s.mem (input seg) (addr seg i lane.val)).read .real).f32
    ((s.mem (pPort seg) (addr seg i lane.val)).read .real).f32
  have allZero (lane : Fin (width seg)) : term lane = zero32 := by
    unfold term
    rw [g _ (bound seg i lane.val), p _ (bound seg i lane.val), read_fp, read_fp]
    exact probability_zero seg _
  have reduced := GradientZeroWords.zero_sum term (fun k => ⟨Bool.false, allZero k⟩)
  rw [reduced, g _ (bound _ _ _), p _ (bound _ _ _), read_fp, read_fp]
  change FP.mul .ieeeValue (FP.sub .ieeeValue zero32 zero32) (Softmax.probabilityWord seg _) = zero32
  rw [GradientZeroWords.sub]
  exact probability_zero seg _

private theorem word (rest : Algebra Word) (rows : Nat) (seg : Segment) (s : State Word)
    (g : Grad seg s)
    (p : MemoryAs s (pPort seg) (8 * area seg) (fun j => fp (Softmax.probabilityWord seg j))) :
    MemoryAs (evaluate rest seg rows s).val (output seg) rows (fun _ => fp zero32) := by
  intro i live
  have insert (j : Fin (width seg)) :
      reduceIndex (shape := [rows, width seg]) 1 Bool.false (⟨i, live⟩, PUnit.unit) j =
        ((⟨i, live⟩ : Fin rows), j, PUnit.unit) := rfl
  simp only [evaluate]
  rw [dense_at rows (output seg) _ _ i live]
  simpa only [addr, insert, Fin.val_mk, Nat.mod_mod, canonical_fp32_load] using
    congrArg fp (derivative seg s i g p)

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (g : Grad seg s)
    (p : MemoryAs s (pPort seg) (8 * area seg) (fun j => fp (Softmax.probabilityWord seg j))) :
    ∃ t, Trace (machine rest) caps (chunk seg) s t ∧ MemoryAs t (output seg) (8 * area seg) (fun _ => fp zero32) := by
  let n := names seg
  let a := relabel n.symm s
  have fixed : n.regions = Equiv.refl RegionName := by cases seg <;> rfl
  have identical : sourceBounds n caps = caps := by cases seg <;> rfl
  let result := evaluate rest seg (8 * area seg) a
  have gi : n.regions (input seg) = input seg := by rw [fixed]; rfl
  have pi : n.regions (pPort seg) = pPort seg := by rw [fixed]; rfl
  have oi : n.regions (output seg) = output seg := by rw [fixed]; rfl
  have g' : Grad seg a := local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory.source_memory (names := n) gi g
  have p' := local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory.source_memory (names := n) pi p
  have safeRun := safe rest seg (8 * area seg) a (by cases seg <;> decide +kernel)
    (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
  exact ⟨relabel n result.val, (source seg).transfer_trace (machine rest) caps s result.val
    result.property (identical.symm ▸ safeRun),
    local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory.target_memory (names := n) oi (word rest _ seg a g' p')⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateSoftmaxAdjoint
