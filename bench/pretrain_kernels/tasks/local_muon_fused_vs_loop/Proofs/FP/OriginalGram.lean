import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MatrixAxes

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalGram

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 16500000
set_option linter.unusedSimpArgs false
def code (stem : String) (input output : RegionName) (rows cols lanes : Nat) : ComputeKernel :=
  muon_register_template [
    "r_row" => stem ++ "_row", "r_col" => stem ++ "_col",
    "r_lane" => stem ++ "_lane", "r_left" => stem ++ "_left",
    "r_right" => stem ++ "_right", "r_value" => stem ++ "_value"]
  (triton {
    r_row = tl.arange($(rows))
    r_col = tl.arange($(cols))
    r_lane = tl.arange($(lanes))
    r_left = tl.load($(input) + (((r_row[:, None] % $(136)) * $(264)) + (r_lane[None, :] % $(264))), dtype=tl.bfloat16)
    r_right = tl.load($(input) + (((r_col[None, :] % $(136)) * $(264)) + (r_lane[:, None] % $(264))), dtype=tl.bfloat16)
    r_value = tl.dot(r_left, r_right)
    r_value = r_value.to(tl.bfloat16)
    tl.store($(output) + ((r_row[:, None] * $(136)) + r_col[None, :]), r_value)
  })

structure Stage where
  input : RegionName
  output : RegionName
  number : Nat

private def numbered (region : String) (n : Nat) : RegionName :=
  if n = 0 then region else region ++ "_" ++ toString n

def stages : List Stage := (List.range 3).flatMap fun g =>
  (List.range 5).map fun k =>
    ⟨if k = 0 then numbered "vdiv" g else numbered "vaddmm" (10*g + 2*k-1),
      numbered "vmm" (5*g + k), 25*g + 6 + 3*k⟩

def stageCode (stage : Stage) : ComputeKernel :=
  code ("r" ++ toString stage.number) stage.input stage.output 136 136 264

theorem narrow_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody = local_muon_fused_vs_loop.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody = local_muon_fused_vs_loop_wide.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices Graph.values

def body (stem : String) (input output : RegionName) (rows cols lanes : Nat) : List ComputeStmt :=
  (code stem input output rows cols lanes).surfaceBody.drop 3

theorem split (stem : String) (input output : RegionName) (rows cols lanes : Nat) :
    (code stem input output rows cols lanes).surfaceBody =
      (MatrixAxes.source stem rows cols lanes).surfaceBody ++ body stem input output rows cols lanes := rfl

private theorem dot_supported (rest : Algebra Word) (p : Option ComputeDType)
    {rows cols lanes : Nat} (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 [] a b) :=
  Graph.supported (scalarModel rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩)
    (batch := []) (m := rows) (k := lanes) (n := cols) a b

def executeBody (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s) :
    {t : State Word // run (model rest) (body stem input output rows cols lanes) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, dot_supported]
  try rfl

theorem safeBody (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (b : RegionName → Nat) (rowFit : rows ≤ 136) (colFit : cols ≤ 136)
    (inputFit : 35904 ≤ b input) (outputFit : 18496 ≤ b output) :
    Safety.traceSafeList (model rest) b (body stem input output rows cols lanes) s := by
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, dot_supported,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro a
    try intro b
    try have row := a.isLt
    try have col := b.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) inputFit
    | exact Nat.lt_of_lt_of_le (by omega) outputFit

def address {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  i.1.val * 136 + i.2.1.val

private theorem address_injective {rows cols : Nat} (fit : cols ≤ 136) :
    Function.Injective (@address rows cols) := by
  intro i j same
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def leftTile (input : RegionName) (s : State Word) (rows lanes : Nat) :
    Values Word .bf16 [rows,lanes] :=
  fun i => (s.mem input (i.1.val % 136 * 264 + i.2.1.val % 264)).read .bf16

private def rightTile (input : RegionName) (s : State Word) (lanes cols : Nat) :
    Values Word .bf16 [lanes,cols] :=
  fun i => (s.mem input (i.2.1.val % 136 * 264 + i.1.val % 264)).read .bf16

private theorem read_zero_dot (rest : Algebra Word) (input : RegionName) (s : State Word)
    (rows cols lanes : Nat) (word : FP.Value .bf16)
    (cells : ∀ i < 35904, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 word) (to32 word) = zero32) :
    Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
      (leftTile input s rows lanes) (rightTile input s lanes cols) =
      (fun _ => store32 zero32) := by
  have result := dot_zero rest (some .fp32) (leftTile input s rows lanes)
    (rightTile input s lanes cols)
  have zeroProducts (i : Fin rows) (j : Fin cols) (k : Fin lanes) :
      FP.mul .ieeeValue (to32 (leftTile input s rows lanes (i,k,PUnit.unit)).bf)
        (to32 (rightTile input s lanes cols (k,j,PUnit.unit)).bf) = zero32 := by
    unfold leftTile rightTile
    rw [cells _ (by omega), cells _ (by omega)]
    simpa only [Cell.read_same] using small
  exact Option.some.inj
    ((dot_supported rest (some .fp32) (leftTile input s rows lanes)
      (rightTile input s lanes cols)).symm.trans (result zeroProducts))

theorem wordsBody (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (colFit : cols ≤ 136) (word : FP.Value .bf16)
    (cells : ∀ i < 35904, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 word) (to32 word) = zero32) :
    ∀ i : TileIndex [rows,cols],
      (executeBody rest stem input output rows cols lanes s axes).val.mem output (address i) =
        Cell.mk .bf16 (store16 zero16) := by
  intro i
  simp only [executeBody]
  erw [State.scatter_readback output (address) _ _ i (address_injective colFit)]
  change Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
      (leftTile input s rows lanes) (rightTile input s lanes cols) i)) = _
  rw [read_zero_dot rest input s rows cols lanes word cells small]
  change Cell.mk .bf16 (store16 (to16 zero32)) = _
  rw [show to16 zero32 = zero16 from by decide +kernel]

theorem frameBody (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s) (r : RegionName) (off : Nat)
    (outside : r ≠ output ∨ ∀ i : TileIndex [rows,cols], off ≠ address i) :
    (executeBody rest stem input output rows cols lanes s axes).val.mem r off = s.mem r off := by
  simp only [executeBody]
  exact State.scatter_frame output (address) _ _ r off (outside.imp_right fun h i _ => h i) _

theorem preservedAxes (rest : Algebra Word) (stem : String) (input output : RegionName)
    (rows cols lanes : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s) :
    MatrixAxes.Ready stem rows cols lanes (executeBody rest stem input output rows cols lanes s axes).val := by
  constructor <;> simp [executeBody, State.setReg, State.scatter_regs, axes.row, axes.col, axes.lane]

attribute [local irreducible] executeBody in
theorem run_matrix (rest : Algebra Word) (b : RegionName → Nat) (stem : String)
    (input output : RegionName) (inputFit : 35904 ≤ b input) (outputFit : 18496 ≤ b output)
    (s : State Word) (word : FP.Value .bf16)
    (cells : ∀ i < 35904, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 word) (to32 word) = zero32) :
    ∃ t, Trace (model rest) b (code stem input output 136 136 264).surfaceBody s t ∧
      (∀ i < 18496, t.mem output i = Cell.mk .bf16 (store16 zero16)) ∧
      StableTopKScratch.Frames [(output,18496)] s t := by
  let pre := MatrixAxes.withAxes stem 136 136 264 s
  have axes := MatrixAxes.axes_ready stem 136 136 264 s
  let result := executeBody rest stem input output 136 136 264 pre axes
  refine ⟨result.val, ?_, ?_, ?_⟩
  · rw [split]
    exact (MatrixAxes.axes_trace (model rest) b stem 136 136 264 s).concat
      ⟨result.property, safeBody rest stem input output 136 136 264 pre axes b
        (by decide) (by decide) inputFit outputFit⟩
  · intro i inside
    let row : Fin 136 := ⟨i / 136, by omega⟩
    let col : Fin 136 := ⟨i % 136, by omega⟩
    have same : address (rows := 136) (cols := 136) (row,col,PUnit.unit) = i := by
      simp only [address,row,col]
      omega
    rw [← same]
    exact wordsBody rest stem input output 136 136 264 pre axes (by decide) word cells small
      (row,col,PUnit.unit)
  · intro r i outside
    rcases outside (output,18496) (by simp) with h | h
    · exact frameBody rest stem input output 136 136 264 pre axes r i (Or.inl h)
    · apply frameBody rest stem input output 136 136 264 pre axes r i
      right
      intro j
      have hr := j.1.isLt
      have hc := j.2.1.isLt
      change 18496 ≤ i at h
      unfold address
      omega

#axiomsClean run_matrix
#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean split
#axiomsClean safeBody
#axiomsClean wordsBody
#axiomsClean frameBody
#axiomsClean preservedAxes

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalGram
