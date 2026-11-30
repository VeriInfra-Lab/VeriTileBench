import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGramLoop

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateGramUpdate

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
    "r_left" => stem ++ "_left", "r_right" => stem ++ "_right", "r_value" => stem ++ "_value",
    "r_group" => stem ++ "_group"]
  (triton {
    r_row = tl.arange($(rows))
    r_col = tl.arange($(cols))
    r_lane = tl.arange($(lanes))
    for r_group in range($(3)) {
      r_left = tl.load($(matrix) + (((r_group % $(3)) * $(18496)) + ((r_row[:, None] % $(136)) * $(136)) + (r_lane[None, :] % $(136))), dtype=tl.bfloat16)
      r_right = tl.load($(input) + (((r_group % $(3)) * $(35904)) + ((r_lane[:, None] % $(136)) * $(264)) + (r_col[None, :] % $(264))), dtype=tl.bfloat16)
      r_value = tl.dot(r_left, r_right)
      r_value = r_value + tl.load($(input) + (((r_group % $(3)) * $(35904)) + ((r_row[:, None] % $(136)) * $(264)) + (r_col[None, :] % $(264))), dtype=tl.bfloat16) * 3.4445
      r_value = r_value.to(tl.bfloat16)
      tl.store($(output) + ((r_group * $(35904)) + (r_row[:, None] * $(264)) + r_col[None, :]), r_value)
    }
  })

structure Stage where
  number : Nat
  matrix : RegionName
  input : RegionName
  output : RegionName

def stages : List Stage := [
  ⟨22,"candidate_vwhere_1","candidate_vdiv","candidate_vbaddbmm"⟩,
  ⟨33,"candidate_vwhere_3","candidate_vbaddbmm","candidate_vbaddbmm_1"⟩,
  ⟨44,"candidate_vwhere_5","candidate_vbaddbmm_1","candidate_vbaddbmm_2"⟩,
  ⟨55,"candidate_vwhere_7","candidate_vbaddbmm_2","candidate_vbaddbmm_3"⟩,
  ⟨66,"candidate_vwhere_9","candidate_vbaddbmm_3","candidate_vbaddbmm_4"⟩]

def stageCode (entry : Stage) : ComputeKernel :=
  code ("r" ++ toString entry.number) entry.matrix entry.input entry.output 136 264 136

theorem narrow_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody =
      local_muon_fused_vs_loop.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode stages[i]).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices Graph.values
set_option linter.unusedSimpArgs false

def body (stem : String) (matrix input output : RegionName) (rows cols lanes : Nat) : List ComputeStmt :=
  match (code stem matrix input output rows cols lanes).surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ statements) => statements
  | _ => []

theorem split (stem : String) (matrix input output : RegionName) (rows cols lanes : Nat) :
    (code stem matrix input output rows cols lanes).surfaceBody =
      (MatrixAxes.source stem rows cols lanes).surfaceBody ++
        [.forRangeDyn (stem ++ "_group") (.constNat 0) (.constNat 3) (.constNat 1)
          (body stem matrix input output rows cols lanes)] := rfl

private theorem dot_supported (rest : Algebra Word) (p : Option ComputeDType)
    {rows cols lanes : Nat} (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 [] a b) :=
  Graph.supported (scalarModel rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩)
    (batch := []) (m := rows) (k := lanes) (n := cols) a b

def execute (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group)) :
    {t : State Word // run (model rest) (body stem matrix input output rows cols lanes) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, reg, dot_supported]
  try rfl

theorem safe (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group))
    (b : RegionName → Nat) (rowFit : rows ≤ 136) (colFit : cols ≤ 264) (groupFit : group < 3)
    (matrixFit : 55488 ≤ b matrix) (inputFit : 107712 ≤ b input) (outputFit : 107712 ≤ b output) :
    Safety.traceSafeList (model rest) b (body stem matrix input output rows cols lanes) s := by
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, reg, dot_supported,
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

def address (group : Nat) {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  group * 35904 + i.1.val * 264 + i.2.1.val

private theorem injective (group : Nat) {rows cols : Nat} (fit : cols ≤ 264) :
    Function.Injective (@address group rows cols) := by
  intro i j same
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def leftTile (matrix : RegionName) (s : State Word) (g rows lanes : Nat) :
    Values Word .bf16 [rows,lanes] :=
  fun i => (s.mem matrix (g % 3 * 18496 + i.1.val % 136 * 136 + i.2.1.val % 136)).read .bf16

private def rightTile (input : RegionName) (s : State Word) (g rows cols : Nat) :
    Values Word .bf16 [rows,cols] :=
  fun i => (s.mem input (g % 3 * 35904 + i.1.val % 136 * 264 + i.2.1.val % 264)).read .bf16

private theorem dot_words (rest : Algebra Word) (matrix input : RegionName) (s : State Word)
    (g rows cols lanes : Nat) (word : FP.Value .bf16)
    (matrixWords : ∀ i < 55488, s.mem matrix i = Cell.mk .bf16 (store16 zero16))
    (inputWords : ∀ i < 107712, s.mem input i = Cell.mk .bf16 (store16 word))
    (product : FP.mul .ieeeValue (to32 zero16) (to32 word) = zero32) :
    Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
      (leftTile matrix s g rows lanes) (rightTile input s g lanes cols) =
      fun _ => store32 zero32 := by
  have products (i : Fin rows) (j : Fin cols) (k : Fin lanes) :
      FP.mul .ieeeValue (to32 (leftTile matrix s g rows lanes (i,k,PUnit.unit)).bf)
        (to32 (rightTile input s g lanes cols (k,j,PUnit.unit)).bf) = zero32 := by
    unfold leftTile rightTile
    rw [matrixWords _ (by omega), inputWords _ (by omega)]
    simpa only [Cell.read_same] using product
  exact Option.some.inj ((dot_supported rest (some .fp32) _ _).symm.trans
    (dot_zero rest (some .fp32) _ _ products))

theorem words (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group))
    (colFit : cols ≤ 264) (word : FP.Value .bf16)
    (matrixWords : ∀ i < 55488, s.mem matrix i = Cell.mk .bf16 (store16 zero16))
    (inputWords : ∀ i < 107712, s.mem input i = Cell.mk .bf16 (store16 word))
    (product : FP.mul .ieeeValue (to32 zero16) (to32 word) = zero32) :
    ∀ i : TileIndex [rows,cols],
      (execute rest stem matrix input output rows cols lanes group s axes reg).val.mem output (address group i) =
        Cell.mk .bf16 (store16 (grow word)) := by
  intro i
  simp only [execute]
  erw [State.scatter_readback output (address group) _ _ i (injective group colFit)]
  have residual (j : TileIndex [rows,cols]) : rightTile input s group rows cols j = store16 word := by
    unfold rightTile
    rw [inputWords _ (by omega), Cell.read_same]
  change Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    ((model rest).binary none .fp32 .add
      (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
        (leftTile matrix s group rows lanes) (rightTile input s group lanes cols) i)
      ((model rest).cast (some .fp32) .bf16 .fp32
        ((model rest).binary (some .fp32) .bf16 .mul (rightTile input s group rows cols i)
          ((model rest).literal (some .fp32) .bf16 3.4445))))) = _
  rw [dot_words rest matrix input s group rows cols lanes word matrixWords inputWords product, residual]
  norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel,
    sourceLiteral, grow, (show FloatDType.fp32 ≠ .bf16 from by decide)] <;> rfl

theorem frame (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group)) (r : RegionName) (off : Nat)
    (outside : r ≠ output ∨ ∀ i : TileIndex [rows,cols], off ≠ address group i) :
    (execute rest stem matrix input output rows cols lanes group s axes reg).val.mem r off = s.mem r off := by
  simp only [execute]
  exact State.scatter_frame output (address group) _ _ r off (outside.imp_right fun h i _ => h i) _

theorem preservedAxes (rest : Algebra Word) (stem : String) (matrix input output : RegionName)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group)) :
    MatrixAxes.Ready stem rows cols lanes (execute rest stem matrix input output rows cols lanes group s axes reg).val := by
  constructor <;> simp [execute, State.setReg, State.scatter_regs, axes.row, axes.col, axes.lane]

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean words
#axiomsClean frame
#axiomsClean preservedAxes

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateGramUpdate
