import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowReduction

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowReferenceDots

open VeriTile Triton FP.Structural
open SparseOverflowWords (projected referenceTerm referenceValue)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word product)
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

inductive Half where
  | later | earlier

def Half.start : Half → Nat
  | .later => 386
  | .earlier => 452

def Half.output : Half → RegionName
  | .later => "vbmm_6"
  | .earlier => "vbmm_10"

def Half.weights : Half → RegionName
  | .later => "vto_copy_25"
  | .earlier => "vto_copy_22"

private def Half.group : Half → RegName
  | .later => "r74_group"
  | .earlier => "r87_group"

private def Half.row : Half → RegName
  | .later => "r74_row"
  | .earlier => "r87_row"

private def Half.col : Half → RegName
  | .later => "r74_col"
  | .earlier => "r87_col"

private def Half.lane : Half → RegName
  | .later => "r74_lane"
  | .earlier => "r87_lane"

private def Half.base : Half → Nat
  | .later => 131072
  | .earlier => 0

private abbrev limits := local_mla_fa4_absorb_vs_nonabsorb_dx.BufferBounds.bounds
private abbrev Weights (s : State Word) (r : RegionName) :=
  MemoryAs s r 131072 (fun i => bf (word i))

private def code (rows cols : Nat) (half : Half) : ComputeKernel :=
  let vmm_4 : RegionName := "vmm_4"
  let vto_copy_25 : RegionName := "vto_copy_25"
  let vto_copy_22 : RegionName := "vto_copy_22"
  let vbmm_6 : RegionName := "vbmm_6"
  let vbmm_10 : RegionName := "vbmm_10"
  match half with
  | .later => triton {
      r74_row = tl.arange($(rows))
      r74_col = tl.arange($(cols))
      r74_lane = tl.arange($(128))
      for r74_group in range($(8)) {
        r74_left = tl.load($(vto_copy_25) + (((((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r74_group % $(8)) * $(16384)) + (r74_lane[None, :] * $(128)) + r74_row[:, None]) % $(128))), dtype=tl.bfloat16)
        r74_right = tl.load($(vmm_4) + (((((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r74_group % $(8)) * $(16384)) + (r74_lane[:, None] * $(128)) + r74_col[None, :]) % $(128)) + $(131072)), dtype=tl.bfloat16)
        r74_value = tl.dot(r74_left, r74_right)
        r74_value = r74_value.to(tl.bfloat16)
        tl.store($(vbmm_6) + ((r74_group * $(16384)) + (r74_row[:, None] * $(128)) + r74_col[None, :]), r74_value)
      }
    }
  | .earlier => triton {
      r87_row = tl.arange($(rows))
      r87_col = tl.arange($(cols))
      r87_lane = tl.arange($(128))
      for r87_group in range($(8)) {
        r87_left = tl.load($(vto_copy_22) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) / $(16384)) % $(8)) * $(16384)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[None, :] * $(128)) + r87_row[:, None]) % $(128))), dtype=tl.bfloat16)
        r87_right = tl.load($(vmm_4) + (((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(128)) % $(128)) * $(1024)) + ((((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) / $(16384)) % $(8)) * $(128)) + ((((r87_group % $(8)) * $(16384)) + (r87_lane[:, None] * $(128)) + r87_col[None, :]) % $(128))), dtype=tl.bfloat16)
        r87_value = tl.dot(r87_left, r87_right)
        r87_value = r87_value.to(tl.bfloat16)
        tl.store($(vbmm_10) + ((r87_group * $(16384)) + (r87_row[:, None] * $(128)) + r87_col[None, :]), r87_value)
      }
    }

private theorem source (half : Half) :
    (code 128 128 half).surfaceBody = (local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.original.surfaceBody.drop half.start).take 4 := by
  cases half <;> rfl

private abbrev axesCode (rows cols : Nat) (half : Half) := (code rows cols half).surfaceBody.take 3

private def groupCode (rows cols : Nat) (half : Half) : List ComputeStmt :=
  match ((code rows cols half).surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

private theorem partition (rows cols : Nat) (half : Half) :
    (code rows cols half).surfaceBody = axesCode rows cols half ++
      [.forRangeDyn half.group (.constNat 0) (.constNat 8) (.constNat 1) (groupCode rows cols half)] := by
  cases half <;> rfl

private structure Axes (half : Half) (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] half.row = some (fun i => i.1.val)
  col : s.regs .nat [cols] half.col = some (fun i => i.1.val)
  lane : s.regs .nat [128] half.lane = some (fun i => i.1.val)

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
  cases half <;> constructor <;> simp [prepare, Half.row, Half.col, Half.lane, State.setReg]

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
      (s.setReg half.group .nat [] (fun _ => g)) = some t} := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [Half.row, Half.col, Half.lane] at a b c
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      Half.group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, supported16, supported32, supportedUntyped, canonical_fp32_load, a, b, c]
    try rfl

private theorem work_safe (rest : Algebra Word) (half : Half) (rows cols : Nat) (s : State Word)
    (g : Nat) (axes : Axes half rows cols s) (rowsFit : rows ≤ 128) (colsFit : cols ≤ 128)
    (live : g < 8) (left : 131072 ≤ limits half.weights) (right : 262144 ≤ limits "vmm_4")
    (out : 131072 ≤ limits half.output) :
    Safety.traceSafeList (model rest) limits (groupCode rows cols half)
      (s.setReg half.group .nat [] (fun _ => g)) := by
  have a := axes.row
  have b := axes.col
  have c := axes.lane
  cases half <;> simp only [Half.row, Half.col, Half.lane, Half.output, Half.weights] at a b c left out
  all_goals
    simp [groupCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      Half.group, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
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
    simp [work, Half.row, Half.col, Half.lane, State.setReg, State.scatter_regs] <;>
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

private def weightAddress (g row lane : Nat) : Nat :=
  let i := g % 8 * 16384 + lane * 128 + row
  i / 16384 % 8 * 16384 + i / 128 % 128 * 128 + i % 128

private theorem weight_fit (g row lane : Nat) : weightAddress g row lane < 131072 := by
  have fit (group offset column : Nat) :
      group % 8 * 16384 + offset % 128 * 128 + column % 128 < 131072 := by omega
  exact fit _ _ _

private def gradientAddress (base g col lane : Nat) : Nat :=
  let i := g % 8 * 16384 + lane * 128 + col
  i / 128 % 128 * 1024 + i / 16384 % 8 * 128 + i % 128 + base

private theorem gradient_fit (half : Half) (g col lane : Nat) :
    gradientAddress half.base g col lane < 262144 := by
  cases half <;> simp only [gradientAddress, Half.base] <;> omega

private def keyOf (i : Nat) : Fin 128 := ⟨i / 128 % 128, Nat.mod_lt _ (by decide)⟩

def result (half : Half) (i : Nat) : FP.Value .bf16 :=
  if half.base = 0 ∧ i / 16384 = 0 ∧ i % 128 = 0 then referenceValue (keyOf i) else plus16

private abbrev Upstream (s : State Word) :=
  MemoryAs s "vmm_4" 262144 (fun i => bf (projected i))

private abbrev ValuesWritten (s : State Word) (half : Half) (width : Nat) :=
  MemoryAs s half.output width (fun i => bf (result half i))

private theorem weight_at (g row lane : Nat) (hg : g < 8) (hr : row < 128) (hl : lane < 128) :
    word (weightAddress g row lane) = FP.cast .bf16 .ieeeValue
      (local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability.probability ⟨lane, hl⟩ ⟨row, hr⟩) := by
  apply congrArg (FP.cast .bf16 .ieeeValue)
  change local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability.probability
      ⟨weightAddress g row lane / 128 % 128, Nat.mod_lt _ (by decide)⟩ ⟨weightAddress g row lane % 128, Nat.mod_lt _ (by decide)⟩ = _
  congr 1 <;> apply Fin.ext <;> dsimp only [weightAddress] <;> omega

private theorem product_at (half : Half) (s : State Word) (g row col lane : Nat)
    (hg : g < 8) (hr : row < 128) (hc : col < 128) (hl : lane < 128)
    (left : Weights s half.weights) (right : Upstream s) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ((s.mem half.weights (weightAddress g row lane)).read .bf16).bf)
      (FP.cast .fp32 .ieeeValue ((s.mem "vmm_4" (gradientAddress half.base g col lane)).read .bf16).bf) =
    if half.base = 0 ∧ g = 0 ∧ col = 0 then
      if lane = 1 then referenceTerm 1 ⟨row, hr⟩
      else if lane = 2 then referenceTerm 2 ⟨row, hr⟩ else zero32
    else zero32 := by
  rw [left _ (weight_fit g row lane), right _ (gradient_fit half g col lane)]
  simp only [read_bf]
  have addr : gradientAddress half.base g col lane = half.base + lane * 1024 + g * 128 + col := by
    dsimp only [gradientAddress]; omega
  change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (word (weightAddress g row lane)))
    (FP.cast .fp32 .ieeeValue (projected (gradientAddress half.base g col lane))) = _
  rw [addr]
  unfold projected
  by_cases live : half.base = 0 ∧ g = 0 ∧ col = 0
  · rw [if_pos live, live.1, live.2.1, live.2.2]
    by_cases first : lane = 1
    · subst lane
      rw [if_pos (by decide), if_pos rfl, weight_at 0 row 1 (by decide) hr (by decide)]
      rfl
    · by_cases second : lane = 2
      · subst lane
        rw [if_pos (by decide), if_neg (by decide), if_pos rfl, weight_at 0 row 2 (by decide) hr (by decide)]
        rfl
      · have absent : ¬ (0 + lane * 1024 + 0 * 128 + 0 = 1024 ∨ 0 + lane * 1024 + 0 * 128 + 0 = 2048) := by omega
        rw [if_neg absent, if_neg first, if_neg second, product]
  · have absent : ¬ (half.base + lane * 1024 + g * 128 + col = 1024 ∨
        half.base + lane * 1024 + g * 128 + col = 2048)  := by
        have baseCases : half.base = 0 ∨ half.base = 131072 := by cases half <;> decide
        rcases baseCases with zero | high
        · rw [zero] at live ⊢
          omega
        · rw [high]
          omega
    rw [if_neg absent, if_neg live, product]

private theorem dot_word (rest : Algebra Word) (half : Half) {m n : Nat}
    (left : Values Word .bf16 [m,128]) (right : Values Word .bf16 [128,n])
    (i : TileIndex [m,n]) (g : Nat) (rowFit : i.1.val < 128) (colFit : i.2.1.val < 128)
    (products : ∀ l : Fin 128,
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1,l,PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (right (l,i.2.1,PUnit.unit)).bf) =
        if half.base = 0 ∧ g = 0 ∧ i.2.1.val = 0 then
          if l.val = 1 then referenceTerm 1 ⟨i.1.val, rowFit⟩
          else if l.val = 2 then referenceTerm 2 ⟨i.1.val, rowFit⟩ else zero32
        else zero32) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf (result half (address g i)) := by
  have key : keyOf (address g i) = ⟨i.1.val, rowFit⟩ := by
    apply Fin.ext
    dsimp only [keyOf,address]; omega
  have active : ((address g i) / 16384 = 0 ∧ (address g i) % 128 = 0) ↔ g = 0 ∧ i.2.1.val = 0 := by
    dsimp only [address]; omega
  unfold result
  by_cases live : half.base = 0 ∧ g = 0 ∧ i.2.1.val = 0
  · rw [if_pos ⟨live.1, active.mpr live.2⟩, key,
      SparseOverflowReduction.reference_dot rest _ _ _ ⟨i.1.val, rowFit⟩
        (fun lane => (products lane).trans (if_pos live))]
    rfl
  · rw [if_neg (fun h => live ⟨h.1, active.mp h.2⟩)]
    exact local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 rest (by decide) _ _ _
      (fun lane => (products lane).trans (if_neg live))

private theorem words (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (groupFit : g < 8) (rowsFit : m ≤ 128) (colsFit : n ≤ 128)
    (left : Weights s half.weights) (right : Upstream s) (i : TileIndex [m,n]) :
    (work rest half m n s g axes).val.mem half.output (address g i) = bf (result half (address g i)) := by
  have rowFit := i.1.isLt.trans_le rowsFit
  have colFit := i.2.1.isLt.trans_le colsFit
  cases half <;> simp only [work, Half.output]
  · erw [State.scatter_readback "vbmm_6" (address g) _ _ i (injective_address m n g colsFit)]
    apply dot_word rest .later _ _ i g rowFit colFit
    intro l
    exact product_at .later s g i.1.val i.2.1.val l.val groupFit rowFit colFit l.isLt left right
  · erw [State.scatter_readback "vbmm_10" (address g) _ _ i (injective_address m n g colsFit)]
    apply dot_word rest .earlier _ _ i g rowFit colFit
    intro l
    exact product_at .earlier s g i.1.val i.2.1.val l.val groupFit rowFit colFit l.isLt left right

private theorem frame (rest : Algebra Word) (half : Half) (m n : Nat) (s : State Word)
    (g : Nat) (axes : Axes half m n s) (r : RegionName) (i : Nat)
    (outside : r ≠ half.output ∨ ∀ j : TileIndex [m, n], i ≠ address g j) :
    (work rest half m n s g axes).val.mem r i = s.mem r i := by
  cases half <;> simp only [work, Half.output] at outside ⊢
  · exact State.scatter_frame "vbmm_6" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _
  · exact State.scatter_frame "vbmm_10" (address g) _ _ r i
      (outside.imp_right (fun h j _ => h j)) _

#axiomsClean source
#axiomsClean work_safe
#axiomsClean words

private structure Progress (half : Half) (start : State Word) (g : Nat) (s : State Word) : Prop where
  axes : Axes half 128 128 s
  values : ValuesWritten s half (g * 16384)
  frame : ∀ (r : RegionName) (i : Nat), r ≠ half.output → s.mem r i = start.mem r i

attribute [local irreducible] work in
private theorem advance (rest : Algebra Word) (half : Half) (s : State Word)
    (left : Weights s half.weights) (right : Upstream s)
    (g : Nat) (p : State Word) (live : g < 8) (known : Progress half s g p) :
    ∃ t, Trace (model rest) limits (groupCode 128 128 half) (p.setReg half.group .nat [] (fun _ => g)) t ∧
      Progress half s (g + 1) t := by
  let t := work rest half 128 128 p g known.axes
  have ran : Trace (model rest) limits (groupCode 128 128 half) (p.setReg half.group .nat [] (fun _ => g)) t.val :=
    ⟨t.property, work_safe rest half 128 128 p g known.axes (Nat.le_refl _) (Nat.le_refl _) live
      (by cases half <;> decide +kernel) (by decide +kernel) (by cases half <;> decide +kernel)⟩
  have readLeft : Weights p half.weights := fun i valid =>
    (known.frame half.weights i (by cases half <;> decide)).trans (left i valid)
  have readRight : Upstream p := fun i valid =>
    (known.frame "vmm_4" i (by cases half <;> decide)).trans (right i valid)
  refine ⟨t.val, ran, keep_axes rest half 128 128 p g known.axes, ?_, ?_⟩
  · intro i valid
    by_cases earlier : i < g * 16384
    · have disjoint (j : TileIndex [128, 128]) : i ≠ address g j := by unfold address; omega
      exact (frame rest half 128 128 p g known.axes half.output i (Or.inr disjoint)).trans
        (known.values i earlier)
    · let cell : TileIndex [128, 128] :=
        (⟨(i - g * 16384) / 128, by omega⟩, ⟨i % 128, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
      have located : address g cell = i := by dsimp [address, cell]; omega
      have cellWord := words rest half 128 128 p g known.axes live
        (Nat.le_refl _) (Nat.le_refl _) readLeft readRight cell
      exact (congrArg (t.val.mem half.output) located).symm.trans
        (cellWord.trans (congrArg (fun j => bf (result half j)) located))
  · intro r i outside
    exact (frame rest half 128 128 p g known.axes r i (Or.inl outside)).trans (known.frame r i outside)

private theorem prepare_frame (rest : Algebra Word) (half : Half) (s : State Word) :
    (prepare rest half 128 128 s).val.mem = s.mem := by cases half <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.original prepare work in
theorem execute (rest : Algebra Word) (half : Half) (s : State Word)
    (left : Weights s half.weights) (right : Upstream s) :
    ∃ t, Trace (model rest) limits ((local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels.original.surfaceBody.drop half.start).take 4) s t ∧
      ValuesWritten t half 131072 := by
  let a := prepare rest half 128 128 s
  have start : Trace (model rest) limits (axesCode 128 128 half) s a.val :=
    ⟨a.property, prepare_safe rest half 128 128 s⟩
  have ready : Progress half s 0 a.val := by
    refine ⟨axes_ready rest half 128 128 s, ?_, ?_⟩
    · intro i valid
      omega
    · intro r i _
      exact congrFun (congrFun (prepare_frame rest half s) r) i
  obtain ⟨t, loop, out⟩ := indexed_loop (model rest) limits half.group 8 (groupCode 128 128 half)
    (Progress half s) a.val ready (advance rest half s left right)
  exact ⟨t, pin (start.concat loop) ((partition 128 128 half).symm.trans (source half)), out.values⟩

theorem first_reference : result .earlier 0 = FP.Value.ofBits .bf16 0x7f55 := SparseOverflowWords.first_reference

#axiomsClean first_reference
#axiomsClean advance
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowReferenceDots
