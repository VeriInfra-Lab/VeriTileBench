import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateQueryGradient.Last

open VeriTile Triton FP.Structural
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_absorb_varlen_dx
open CandidateScoreWiden (Segment width)
open ScoreNormalization
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev machine (rest : Algebra Word) := backend (withBf16Add rest)
private abbrev limits := WitnessInput.bounds

private def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vbmm_11 : RegionName := "candidate_vbmm_11"
  let candidate_vmul_24 : RegionName := "candidate_vmul_24"
  let candidate_vto_copy_29 : RegionName := "candidate_vto_copy_29"
  triton {
    r104_row = tl.arange($(rows))
    r104_col = tl.arange($(cols))
    r104_lane = tl.arange($(64))
    for r104_group in range($(8)) {
      r104_left = tl.load($(candidate_vmul_24) + (((((((r104_group % $(8)) * $(4096)) + (r104_row[:, None] * $(64)) + r104_lane[None, :]) / $(4096)) % $(8)) * $(4096)) + ((((((r104_group % $(8)) * $(4096)) + (r104_row[:, None] * $(64)) + r104_lane[None, :]) / $(64)) % $(64)) * $(64)) + ((((r104_group % $(8)) * $(4096)) + (r104_row[:, None] * $(64)) + r104_lane[None, :]) % $(64))), dtype=tl.float32)
      r104_right = tl.load($(candidate_vto_copy_29) + (((((((r104_group % $(8)) * $(16384)) + (r104_col[None, :] * $(64)) + r104_lane[:, None]) / $(16384)) % $(8)) * $(16384)) + (((((r104_group % $(8)) * $(16384)) + (r104_col[None, :] * $(64)) + r104_lane[:, None]) % $(64)) * $(256)) + (((((r104_group % $(8)) * $(16384)) + (r104_col[None, :] * $(64)) + r104_lane[:, None]) / $(64)) % $(256))), dtype=tl.float32)
      r104_value = tl.dot(r104_left, r104_right)
      r104_value = r104_value.to(tl.float32)
      tl.store($(candidate_vbmm_11) + ((r104_group * $(16384)) + (r104_row[:, None] * $(256)) + r104_col[None, :]), r104_value)
    }
  }

private theorem source :
    (code 64 256).surfaceBody = (Kernels.candidate.surfaceBody.drop 539).take 4 := by
  rfl

private abbrev axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

private def groupCode (rows cols : Nat) : List ComputeStmt :=
  match ((code rows cols).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

private theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++
      [.forRangeDyn "r104_group" (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols)] := by
  rfl

private structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r104_row" = some (fun i => i.1.val)
  col : s.regs .nat [cols] "r104_col" = some (fun i => i.1.val)
  lane : s.regs .nat [64] "r104_lane" = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
       evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim]
  try rfl

private theorem axes_ready (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Safety.traceSafeList (machine rest) limits (axesCode rows cols) s := by
    simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, Safety.traceSafeList,
      Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]

private def work (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) :
    {t : State Word // run (machine rest) (groupCode rows cols)
      (s.setReg "r104_group" .nat [] (fun _ => g)) = some t} := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, a, b, c]
    try rfl

private theorem work_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) (rowsFit : rows ≤ 64) (colsFit : cols ≤ 256)
    (live : g < 8) (left : 32768 ≤ limits "candidate_vmul_24") (right : 131072 ≤ limits "candidate_vto_copy_29")
    (out : 131072 ≤ limits "candidate_vbmm_11") :
    Safety.traceSafeList (machine rest) limits (groupCode rows cols)
      (s.setReg "r104_group" .nat [] (fun _ => g)) := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  all_goals
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive, a, b, c]
    repeat' constructor
    all_goals
      try intro i
      try intro j
      try have hi := i.isLt
      try have hj := j.isLt
      first
      | refine Nat.lt_of_lt_of_le ?_ out
        first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
      | refine Nat.lt_of_lt_of_le ?_ left
        first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
      | refine Nat.lt_of_lt_of_le ?_ right
        first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem keep_axes (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes rows cols s) : Axes rows cols (work rest rows cols s g axes).val := by
  constructor <;>
    simp [work, State.setReg, State.scatter_regs] <;>
    first | exact axes.row | exact axes.col | exact axes.lane

private def address {m n : Nat} (g : Nat) (index : TileIndex [m, n]) :=
  g * 16384 + index.1.val * 256 + index.2.1.val

private theorem injective_address (m n g : Nat) (colsFit : n ≤ 256) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def leftAddr (g i j : Nat) : Nat :=
  (g % 8 * 4096 + i * 64 + j) / 4096 % 8 * 4096 +
    (g % 8 * 4096 + i * 64 + j) / 64 % 64 * 64 +
    (g % 8 * 4096 + i * 64 + j) % 64

private def rightAddr (g i j : Nat) : Nat :=
  let cell := g % 8 * 16384 + i * 64 + j
  cell / 16384 % 8 * 16384 + cell % 64 * 256 + cell / 64 % 256

private theorem left_bound (g i j : Nat) : leftAddr g i j < 32768 := by unfold leftAddr; omega
private theorem right_bound (g i j : Nat) : rightAddr g i j < 131072 := by
  simp only [rightAddr]
  omega

private abbrev Left (s : State Word) := MemoryAs s "candidate_vmul_24" 32768 (fun _ => fp zero32)
def Right (s : State Word) : Prop :=
  ∀ i, i < 131072 → ∃ v : FP.Value .fp32, s.mem "candidate_vto_copy_29" i = fp v ∧
    if i % 256 = 0 then v = WideScoreWords.headWord Bool.false
    else local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero v
private abbrev Output (s : State Word) (n : Nat) := MemoryAs s "candidate_vbmm_11" n (fun _ => fp zero32)

private theorem words (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes m n s) (colsFit : n ≤ 256)
    (left : Left s) (right : Right s) (i : TileIndex [m, n]) :
    (work rest m n s g axes).val.mem "candidate_vbmm_11" (address g i) = fp zero32 := by
  have unchanged (w : Word) : (machine rest).cast (some .fp32) .real .real w = w := rfl
  simp only [work, unchanged]
  erw [State.scatter_readback "candidate_vbmm_11" (address g) _ _ i (injective_address m n g colsFit)]
  let a : Values Word .real [m, 64] :=
    fun j => (s.mem "candidate_vmul_24" (leftAddr g j.1.val j.2.1.val)).read .real
  let b : Values Word .real [64, n] :=
    fun j => (s.mem "candidate_vto_copy_29" (rightAddr g j.2.1.val j.1.val)).read .real
  change Cell.mk .real (values (scalar (arithmetic (primitive (withBf16Add rest)))) .fp32 .fp32 [] a b i) = _
  apply congrArg (Cell.mk .real)
  apply GradientZeroWords.dot (primitive (withBf16Add rest)) a b i
  intro l
  obtain ⟨v, read, category⟩ := right _ (right_bound g i.2.1.val l.val)
  change FP.mul .ieeeValue ((s.mem "candidate_vmul_24" (leftAddr g i.1.val l.val)).read .real).f32
    ((s.mem "candidate_vto_copy_29" (rightAddr g i.2.1.val l.val)).read .real).f32 |> local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.IsZero
  rw [left _ (left_bound g i.1.val l.val), read, read_fp, read_fp]
  apply GradientZeroWords.right_head Bool.false
  split at category
  · exact Or.inl category
  · exact Or.inr category

private theorem frame (rest : Algebra Word) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes m n s) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vbmm_11" ∨ ∀ j : TileIndex [m, n], i ≠ address g j) :
    (work rest m n s g axes).val.mem r i = s.mem r i := by
  simp only [work]
  exact State.scatter_frame "candidate_vbmm_11" (address g) _ _ r i
    (outside.imp_right (fun h j _ => h j)) _

private structure Progress (start : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes 64 256 s
  values : Output s (g * 16384)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ "candidate_vbmm_11" → s.mem r i = start.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (s : State Word)
    (left : Left s) (right : Right s)
    (g : Nat) (p : State Word) (live : g < 8) (known : Progress s g p) :
    ∃ t, Trace (machine rest) limits (groupCode 64 256) (p.setReg "r104_group" .nat [] (fun _ => g)) t ∧
      Progress s (g + 1) t := by
  let t := work rest 64 256 p g known.axes
  have ran : Trace (machine rest) limits (groupCode 64 256) (p.setReg "r104_group" .nat [] (fun _ => g)) t.val :=
    ⟨t.property, work_safe rest 64 256 p g known.axes (Nat.le_refl _) (Nat.le_refl _) live
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have readLeft : Left p := fun i hi => (known.frame "candidate_vmul_24" i (by decide)).trans (left i hi)
  have readRight : Right p := by
    intro i hi
    obtain ⟨v, cell, fact⟩ := right i hi
    exact ⟨v, (known.frame "candidate_vto_copy_29" i (by decide)).trans cell, fact⟩
  refine ⟨t.val, ran, keep_axes rest 64 256 p g known.axes, ?_, ?_⟩
  · intro i valid
    by_cases earlier : i < g * 16384
    · have disjoint (j : TileIndex [64, 256]) : i ≠ address g j := by unfold address; omega
      exact (frame rest 64 256 p g known.axes "candidate_vbmm_11" i (Or.inr disjoint)).trans (known.values i earlier)
    · let cell : TileIndex [64, 256] :=
        (⟨(i - g * 16384) / 256, by omega⟩, ⟨i % 256, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have located : address g cell = i := by dsimp [address, cell]; omega
      exact (congrArg (t.val.mem "candidate_vbmm_11") located).symm.trans
        (words rest 64 256 p g known.axes (Nat.le_refl _) readLeft readRight cell)
  · intro r i outside
    exact (frame rest 64 256 p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)

private theorem prepare_frame (rest : Algebra Word) (s : State Word) :
    (prepare rest 64 256 s).val.mem = s.mem := rfl

attribute [local irreducible] Kernels.candidate prepare work in
theorem execute (rest : Algebra Word) (s : State Word) (left : Left s) (right : Right s) :
    ∃ t, Trace (machine rest) limits ((Kernels.candidate.surfaceBody.drop 539).take 4) s t ∧
      Output t 131072 := by
  let a := prepare rest 64 256 s
  have start : Trace (machine rest) limits (axesCode 64 256) s a.val :=
    ⟨a.property, prepare_safe rest 64 256 s⟩
  have ready : Progress s 0 a.val := by
    refine ⟨axes_ready rest 64 256 s, ?_, ?_⟩
    · intro i valid
      omega
    · intro r i _
      exact congrFun (congrFun (prepare_frame rest s) r) i
  obtain ⟨t, loop, out⟩ := indexed_loop (machine rest) limits "r104_group" 8 (groupCode 64 256)
    (Progress s) a.val ready (advance rest s left right)
  exact ⟨t, pin (start.concat loop) ((partition 64 256).symm.trans source), out.values⟩

#axiomsClean source
#axiomsClean work_safe
#axiomsClean words
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateQueryGradient.Last
