import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalGram

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalRectangular

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 13000000

def code (stem : String) (matrix input output : RegionName) (rows cols lanes : Nat) : ComputeKernel :=
  muon_register_template [
    "r_row" => stem ++ "_row", "r_col" => stem ++ "_col", "r_lane" => stem ++ "_lane",
    "r_left" => stem ++ "_left", "r_right" => stem ++ "_right", "r_value" => stem ++ "_value"]
  (triton {
    r_row = tl.arange($(rows))
    r_col = tl.arange($(cols))
    r_lane = tl.arange($(lanes))
    r_left = tl.load($(matrix) + (((r_row[:, None] % $(136)) * $(136)) + (r_lane[None, :] % $(136))), dtype=tl.bfloat16)
    r_right = tl.load($(input) + (((r_lane[:, None] % $(136)) * $(264)) + (r_col[None, :] % $(264))), dtype=tl.bfloat16)
    r_value = tl.dot(r_left, r_right)
    r_value = r_value + tl.load($(input) + (((r_row[:, None] % $(136)) * $(264)) + (r_col[None, :] % $(264))), dtype=tl.bfloat16) * 3.4445
    r_value = r_value.to(tl.bfloat16)
    tl.store($(output) + ((r_row[:, None] * $(264)) + r_col[None, :]), r_value)
  })

structure Stage where
  number : Nat
  matrix : RegionName
  input : RegionName
  output : RegionName

private def numbered (base : String) (n : Nat) : RegionName :=
  if n = 0 then base else base ++ "_" ++ toString n

def stages : List Stage := (List.range 3).flatMap fun g =>
  (List.range 5).map fun k =>
    ⟨25*g + 8 + 3*k, numbered "vaddmm" (10*g+2*k),
      if k = 0 then numbered "vdiv" g else numbered "vaddmm" (10*g+2*k-1),
      numbered "vaddmm" (10*g+2*k+1)⟩

def stageCode (entry : Stage) : ComputeKernel :=
  code ("r" ++ toString entry.number) entry.matrix entry.input entry.output 136 264 136

theorem narrow_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices Graph.values
set_option linter.unusedSimpArgs false

def body (stem : String) (matrix input output : RegionName) (rows cols lanes : Nat) : List ComputeStmt :=
  (code stem matrix input output rows cols lanes).surfaceBody.drop 3

theorem split (stem : String) (matrix input output : RegionName) (rows cols lanes : Nat) :
    (code stem matrix input output rows cols lanes).surfaceBody =
      (MatrixAxes.source stem rows cols lanes).surfaceBody ++ body stem matrix input output rows cols lanes := rfl

private theorem dot_supported (rest : Algebra Word) (p : Option ComputeDType)
    {rows cols lanes : Nat} (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 [] a b) :=
  Graph.supported (scalarModel rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩)
    (batch := []) (m := rows) (k := lanes) (n := cols) a b

def execute (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s) :
    {t : State Word // run (model rest) (body stem matrix input output rows cols lanes) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, dot_supported]
  try rfl

theorem safe (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (b : RegionName → Nat) (rowFit : rows ≤ 136) (colFit : cols ≤ 264)
    (matrixFit : 18496 ≤ b matrix) (inputFit : 35904 ≤ b input) (outputFit : 35904 ≤ b output) :
    Safety.traceSafeList (model rest) b (body stem matrix input output rows cols lanes) s := by
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, dot_supported,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro a
    try intro b
    try have row := a.isLt
    try have col := b.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) matrixFit
    | exact Nat.lt_of_lt_of_le (by omega) inputFit
    | exact Nat.lt_of_lt_of_le (by omega) outputFit

def address {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val * 264 + i.2.1.val

private theorem injective {rows cols : Nat} (fit : cols ≤ 264) :
    Function.Injective (@address rows cols) := by
  intro i j same
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def leftTile (matrix : RegionName) (s : State Word) (rows lanes : Nat) :
    Values Word .bf16 [rows,lanes] :=
  fun i => (s.mem matrix (i.1.val % 136 * 136 + i.2.1.val % 136)).read .bf16

private def rightTile (input : RegionName) (s : State Word) (rows cols : Nat) :
    Values Word .bf16 [rows,cols] :=
  fun i => (s.mem input (i.1.val % 136 * 264 + i.2.1.val % 264)).read .bf16

private theorem dot_words (rest : Algebra Word) (matrix input : RegionName) (s : State Word)
    (rows cols lanes : Nat) (word : FP.Value .bf16)
    (matrixWords : ∀ i < 18496, s.mem matrix i = Cell.mk .bf16 (store16 zero16))
    (inputWords : ∀ i < 35904, s.mem input i = Cell.mk .bf16 (store16 word))
    (product : FP.mul .ieeeValue (to32 zero16) (to32 word) = zero32) :
    Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
      (leftTile matrix s rows lanes) (rightTile input s lanes cols) =
      fun _ => store32 zero32 := by
  have products (i : Fin rows) (j : Fin cols) (k : Fin lanes) :
      FP.mul .ieeeValue (to32 (leftTile matrix s rows lanes (i,k,PUnit.unit)).bf)
        (to32 (rightTile input s lanes cols (k,j,PUnit.unit)).bf) = zero32 := by
    unfold leftTile rightTile
    rw [matrixWords _ (by omega), inputWords _ (by omega)]
    simpa only [Cell.read_same] using product
  exact Option.some.inj ((dot_supported rest (some .fp32) _ _).symm.trans
    (dot_zero rest (some .fp32) _ _ products))

theorem words (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (colFit : cols ≤ 264) (word : FP.Value .bf16)
    (matrixWords : ∀ i < 18496, s.mem matrix i = Cell.mk .bf16 (store16 zero16))
    (inputWords : ∀ i < 35904, s.mem input i = Cell.mk .bf16 (store16 word))
    (product : FP.mul .ieeeValue (to32 zero16) (to32 word) = zero32) :
    ∀ i : TileIndex [rows,cols],
      (execute rest stem matrix input output rows cols lanes s axes).val.mem output (address i) =
        Cell.mk .bf16 (store16 (grow word)) := by
  intro i
  simp only [execute]
  erw [State.scatter_readback output (address) _ _ i (injective colFit)]
  have residual (j : TileIndex [rows,cols]) : rightTile input s rows cols j = store16 word := by
    unfold rightTile
    rw [inputWords _ (by omega), Cell.read_same]
  change Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    ((model rest).binary none .fp32 .add
      (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
        (leftTile matrix s rows lanes) (rightTile input s lanes cols) i)
      ((model rest).cast (some .fp32) .bf16 .fp32
        ((model rest).binary (some .fp32) .bf16 .mul (rightTile input s rows cols i)
          ((model rest).literal (some .fp32) .bf16 3.4445))))) = _
  rw [dot_words rest matrix input s rows cols lanes word matrixWords inputWords product, residual]
  norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel,
    sourceLiteral, grow, (show FloatDType.fp32 ≠ .bf16 from by decide)] <;> rfl

theorem frame (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s) (r : RegionName) (off : Nat)
    (outside : r ≠ output ∨ ∀ i : TileIndex [rows,cols], off ≠ address i) :
    (execute rest stem matrix input output rows cols lanes s axes).val.mem r off = s.mem r off := by
  simp only [execute]
  exact State.scatter_frame output (address) _ _ r off (outside.imp_right fun h i _ => h i) _

theorem preservedAxes (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s) :
    MatrixAxes.Ready stem rows cols lanes (execute rest stem matrix input output rows cols lanes s axes).val := by
  constructor <;> simp [execute, State.setReg, State.scatter_regs, axes.row, axes.col, axes.lane]

attribute [local irreducible] execute in
theorem run_matrix (rest : Algebra Word) (b : RegionName → Nat) (stem : String)
    (matrix input output : RegionName) (matrixFit : 18496 ≤ b matrix)
    (inputFit : 35904 ≤ b input) (outputFit : 35904 ≤ b output)
    (s : State Word) (matrixWords : ∀ i < 18496, s.mem matrix i = Cell.mk .bf16 (store16 zero16))
    (inputWords : ∀ i < 35904, s.mem input i = Cell.mk .bf16 (store16 zero16)) :
    ∃ t, Trace (model rest) b (code stem matrix input output 136 264 136).surfaceBody s t ∧
      (∀ i < 35904, t.mem output i = Cell.mk .bf16 (store16 zero16)) ∧
      Frames [(output,35904)] s t := by
  let pre := MatrixAxes.withAxes stem 136 264 136 s
  have axes := MatrixAxes.axes_ready stem 136 264 136 s
  let result := execute rest stem matrix input output 136 264 136 pre axes
  refine ⟨result.val, ?_, ?_, ?_⟩
  · rw [split]
    exact (MatrixAxes.axes_trace (model rest) b stem 136 264 136 s).concat
      ⟨result.property, safe rest stem matrix input output 136 264 136 pre axes b
        (by decide) (by decide) matrixFit inputFit outputFit⟩
  · intro i inside
    let row : Fin 136 := ⟨i / 264, by omega⟩
    let col : Fin 264 := ⟨i % 264, by omega⟩
    have same : address (rows := 136) (cols := 264) (row,col,PUnit.unit) = i := by
      simp only [address,row,col]
      omega
    rw [← same]
    have word := words rest stem matrix input output 136 264 136 pre axes (by decide) zero16
      matrixWords inputWords (by decide +kernel) (row,col,PUnit.unit)
    simpa only [grow_zero] using word
  · intro r i outside
    rcases outside (output,35904) (by simp) with h | h
    · exact frame rest stem matrix input output 136 264 136 pre axes r i (Or.inl h)
    · apply frame rest stem matrix input output 136 264 136 pre axes r i
      right
      intro j
      have hr := j.1.isLt
      have hc := j.2.1.isLt
      change 35904 ≤ i at h
      unfold address
      omega

#axiomsClean run_matrix
#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean words
#axiomsClean frame
#axiomsClean preservedAxes

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalRectangular
