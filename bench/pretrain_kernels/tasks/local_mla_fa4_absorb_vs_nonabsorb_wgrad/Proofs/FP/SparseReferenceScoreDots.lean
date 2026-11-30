import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceScoreDots

open VeriTile Triton FP.Structural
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

open SparseReferenceValueDots (Half)

def start : Half → Nat
  | .later => 390
  | .earlier => 442

def output : Half → RegionName
  | .later => "vbmm_7"
  | .earlier => "vbmm_10"

private def group : Half → RegName
  | .later => "r75_group"
  | .earlier => "r85_group"

private def row : Half → RegName
  | .later => "r75_row"
  | .earlier => "r85_row"

private def col : Half → RegName
  | .later => "r75_col"
  | .earlier => "r85_col"

private def lane : Half → RegName
  | .later => "r75_lane"
  | .earlier => "r85_lane"

private def base : Half → Nat
  | .later => 131072
  | .earlier => 0

private abbrev limits := BufferBounds.bounds

private def code (rows cols : Nat) (half : Half) : ComputeKernel :=
  let vmm_4_ptr : RegionName := "vmm_4"
  let vbmm_1_ptr : RegionName := "vbmm_1"
  let vbmm_7_ptr : RegionName := "vbmm_7"
  let vbmm_10_ptr : RegionName := "vbmm_10"
  match half with
  | .later => triton {
      r75_row = tl.arange($(rows))
      r75_col = tl.arange($(cols))
      r75_lane = tl.arange($(128))
      for r75_group in range($(8)) {
        r75_left = tl.load($(vmm_4_ptr) + (((((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r75_group % $(8)) * $(16384)) + (r75_row[:, None] * $(128)) + r75_lane[None, :]) % $(128)) + $(131072)), dtype=tl.bfloat16)
        r75_right = tl.load($(vbmm_1_ptr) + (((((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) / $(128)) % $(128)) * $(1024)) + ((((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) / $(16384)) % $(8)) * $(128)) + ((((r75_group % $(8)) * $(16384)) + (r75_col[None, :] * $(128)) + r75_lane[:, None]) % $(128)) + $(131072)), dtype=tl.bfloat16)
        r75_value = tl.dot(r75_left, r75_right)
        r75_value = r75_value.to(tl.bfloat16)
        tl.store($(vbmm_7_ptr) + ((r75_group * $(16384)) + (r75_row[:, None] * $(128)) + r75_col[None, :]), r75_value)
      }
    }
  | .earlier => triton {
      r85_row = tl.arange($(rows))
      r85_col = tl.arange($(cols))
      r85_lane = tl.arange($(128))
      for r85_group in range($(8)) {
        r85_left = tl.load($(vmm_4_ptr) + (((((((r85_group % $(8)) * $(16384)) + (r85_row[:, None] * $(128)) + r85_lane[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r85_group % $(8)) * $(16384)) + (r85_row[:, None] * $(128)) + r85_lane[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r85_group % $(8)) * $(16384)) + (r85_row[:, None] * $(128)) + r85_lane[None, :]) % $(128))), dtype=tl.bfloat16)
        r85_right = tl.load($(vbmm_1_ptr) + (((((((r85_group % $(8)) * $(16384)) + (r85_col[None, :] * $(128)) + r85_lane[:, None]) / $(128)) % $(128)) * $(1024)) + ((((((r85_group % $(8)) * $(16384)) + (r85_col[None, :] * $(128)) + r85_lane[:, None]) / $(16384)) % $(8)) * $(128)) + ((((r85_group % $(8)) * $(16384)) + (r85_col[None, :] * $(128)) + r85_lane[:, None]) % $(128))), dtype=tl.bfloat16)
        r85_value = tl.dot(r85_left, r85_right)
        r85_value = r85_value.to(tl.bfloat16)
        tl.store($(vbmm_10_ptr) + ((r85_group * $(16384)) + (r85_row[:, None] * $(128)) + r85_col[None, :]), r85_value)
      }
    }

private theorem source (half : Half) :
    (code 128 128 half).surfaceBody = (Kernels.original.surfaceBody.drop (start half)).take 4 := by
  cases half <;> rfl

private abbrev axesCode (rows cols : Nat) (half : Half) := (code rows cols half).surfaceBody.take 3

private def groupCode (rows cols : Nat) (half : Half) : List ComputeStmt :=
  match ((code rows cols half).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

private theorem partition (rows cols : Nat) (half : Half) :
    (code rows cols half).surfaceBody = axesCode rows cols half ++
      [.forRangeDyn (group half) (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols half)] := by
  cases half <;> rfl

private structure Axes (half : Half) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] (row half) = some (fun i => i.1.val)
  col : s.regs .nat [cols] (col half) = some (fun i => i.1.val)
  lane : s.regs .nat [128] (lane half) = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols half) s = some t} := by
  cases half <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
       evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim]
     try rfl)

private theorem axes_ready (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word) :
    Axes half rows cols (prepare rest half rows cols s).val := by
  cases half <;> constructor <;> simp [prepare, row, col, lane, State.setReg]

private theorem prepare_safe (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word) :
    Safety.traceSafeList (model rest) limits (axesCode rows cols half) s := by
  cases half <;>
    simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, Safety.traceSafeList,
      Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]

private def work (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes half rows cols s) :
    {t : State Word // run (model rest) (groupCode rows cols half)
      (s.setReg (group half) .nat [] (fun _ => g)) = some t} := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [row, col, lane] at a b c
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, a, b, c]
    try rfl

private theorem work_safe (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes half rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (live : g < 8) (left : 262144 ≤ limits "vmm_4") (right : 262144 ≤ limits "vbmm_1")
    (out : 131072 ≤ limits (output half)) :
    Safety.traceSafeList (model rest) limits (groupCode rows cols half)
      (s.setReg (group half) .nat [] (fun _ => g)) := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [row, col, lane, output] at a b c out
  all_goals
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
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

private theorem keep_axes (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes half rows cols s) : Axes half rows cols (work rest half rows cols s g axes).val := by
  cases half <;> constructor <;>
    simp [work, row, col, lane, State.setReg, State.scatter_regs] <;>
    first | exact axes.row | exact axes.col | exact axes.lane

private def address {m n : Nat} (g : Nat) (index : TileIndex [m, n]) :=
  g * 16384 + index.1.val * 128 + index.2.1.val

private theorem injective_address (m n g : Nat) (colsFit : n ≤ 128) :
    Function.Injective (@address m n g) := by
  intro x y same
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def operand (base g row lane : Nat) : Nat :=
  let x := g % 8 * 16384 + row * 128 + lane
  x / 128 % 128 * 1024 + x / 16384 % 8 * 128 + x % 128 + base

private theorem operand_lt (half : Half) (g row lane : Nat) : operand (base half) g row lane < 262144 := by
  cases half <;> simp only [operand, base] <;> omega

private abbrev zeroMemory (s : State Word) (r : RegionName) (n : Nat) :=
  MemoryAs s r n (fun _ => bf plus16)

private abbrev SparseMemory (s : State Word) :=
  MemoryAs s "vmm_4" 262144 (fun i => bf (SparseGradientProjection.projectedGradient i))

private theorem words (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (colsFit : n ≤ 128)
    (left : SparseMemory s) (right : zeroMemory s "vbmm_1" 262144)
    (i : TileIndex [m, n]) : (work rest half m n s g axes).val.mem (output half) (address g i) = bf plus16 := by
  cases half <;> simp only [work, output]
  · erw [State.scatter_readback "vbmm_7" (address g) _ _ i (injective_address m n g colsFit)]
    apply zero_result rest
    intro l
    change FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem "vmm_4"
        (operand 131072 g i.1.val l.val)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "vbmm_1"
        (operand 131072 g i.2.1.val l.val)).read .bf16).bf) = zero32
    rw [left (operand 131072 g i.1.val l.val) (operand_lt .later g i.1.val l.val),
      right (operand 131072 g i.2.1.val l.val) (operand_lt .later g i.2.1.val l.val)]
    simp only [read_bf]
    unfold SparseGradientProjection.projectedGradient
    split <;> decide +kernel
  · erw [State.scatter_readback "vbmm_10" (address g) _ _ i (injective_address m n g colsFit)]
    apply zero_result rest
    intro l
    change FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue ((s.mem "vmm_4"
        (operand 0 g i.1.val l.val)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "vbmm_1"
        (operand 0 g i.2.1.val l.val)).read .bf16).bf) = zero32
    rw [left (operand 0 g i.1.val l.val) (operand_lt .earlier g i.1.val l.val),
      right (operand 0 g i.2.1.val l.val) (operand_lt .earlier g i.2.1.val l.val)]
    simp only [read_bf]
    unfold SparseGradientProjection.projectedGradient
    split <;> decide +kernel

private theorem frame (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (r : RegionName) (i : Nat)
    (outside : r ≠ output half ∨ ∀ j : TileIndex [m, n], i ≠ address g j) :
    (work rest half m n s g axes).val.mem r i = s.mem r i := by
  cases half <;> simp only [work, output] at outside ⊢
  · exact State.scatter_frame "vbmm_7" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _
  · exact State.scatter_frame "vbmm_10" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _

#axiomsClean source
#axiomsClean work_safe
#axiomsClean words

private structure Progress (half : Half) (start : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes half 128 128 s
  values : zeroMemory s (output half) (g * 16384)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ output half → s.mem r i = start.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (half : Half) (s : State Word)
    (left : SparseMemory s) (right : zeroMemory s "vbmm_1" 262144)
    (g : Nat) (p : State Word) (live : g < 8) (known : Progress half s g p) :
    ∃ t, Trace (model rest) limits (groupCode 128 128 half) (p.setReg (group half) .nat [] (fun _ => g)) t ∧
      Progress half s (g + 1) t := by
  let t := work rest half 128 128 p g known.axes
  have ran : Trace (model rest) limits (groupCode 128 128 half) (p.setReg (group half) .nat [] (fun _ => g)) t.val :=
    ⟨t.property, work_safe rest half 128 128 p g known.axes (Nat.le_refl _) (Nat.le_refl _) live
      (by decide +kernel) (by decide +kernel) (by cases half <;> decide +kernel)⟩
  have readLeft : SparseMemory p := fun i valid =>
    (known.frame "vmm_4" i (by cases half <;> decide)).trans (left i valid)
  have readRight : zeroMemory p "vbmm_1" 262144 := fun i valid =>
    (known.frame "vbmm_1" i (by cases half <;> decide)).trans (right i valid)
  refine ⟨t.val, ran, keep_axes rest half 128 128 p g known.axes, ?_, ?_⟩
  · intro i valid
    by_cases earlier : i < g * 16384
    · have disjoint (j : TileIndex [128, 128]) : i ≠ address g j := by unfold address; omega
      exact (frame rest half 128 128 p g known.axes (output half) i (Or.inr disjoint)).trans
        (known.values i earlier)
    · let cell : TileIndex [128, 128] :=
        (⟨(i - g * 16384) / 128, by omega⟩, ⟨i % 128, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have located : address g cell = i := by dsimp [address, cell]; omega
      exact (congrArg (t.val.mem (output half)) located).symm.trans
        (words rest half 128 128 p g known.axes (Nat.le_refl _) readLeft readRight cell)
  · intro r i outside
    exact (frame rest half 128 128 p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)

private theorem prepare_frame (rest : Algebra Word) (half : Half) (s : State Word) :
    (prepare rest half 128 128 s).val.mem = s.mem := by cases half <;> rfl

attribute [local irreducible] Kernels.original prepare work in
theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (left : SparseMemory s) (right : zeroMemory s "vbmm_1" 262144) :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop (start half)).take 4) s t ∧
      zeroMemory t (output half) 131072 := by
  let a := prepare rest half 128 128 s
  have start : Trace (model rest) limits (axesCode 128 128 half) s a.val :=
    ⟨a.property, prepare_safe rest half 128 128 s⟩
  have ready : Progress half s 0 a.val := by
    refine ⟨axes_ready rest half 128 128 s, ?_, ?_⟩
    · intro i valid
      omega
    · intro r i _
      exact congrFun (congrFun (prepare_frame rest half s) r) i
  obtain ⟨t, loop, out⟩ := indexed_loop (model rest) limits (group half) 8 (groupCode 128 128 half)
    (Progress half s) a.val ready (advance rest half s left right)
  exact ⟨t, pin (start.concat loop) ((partition 128 128 half).symm.trans (source half)), out.values⟩

#axiomsClean advance
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferenceScoreDots
