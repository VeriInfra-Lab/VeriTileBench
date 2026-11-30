import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.MatrixAxes

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateGram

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
def inputCols (square : Bool) : Nat := if square then 136 else 264

def inputBlock (square : Bool) : Nat := 136 * inputCols square

def inputLimit (square : Bool) : Nat := 3 * inputBlock square

def code (stem : String) (input output : RegionName) (square : Bool) (rows cols lanes : Nat) : ComputeKernel :=
  muon_register_template [
    "r12_row" => stem ++ "_row", "r12_col" => stem ++ "_col",
    "r12_lane" => stem ++ "_lane", "r12_left" => stem ++ "_left",
    "r12_right" => stem ++ "_right", "r12_value" => stem ++ "_value",
    "r12_group" => stem ++ "_group"]
  (triton {
    r12_row = tl.arange($(rows))
    r12_col = tl.arange($(cols))
    r12_lane = tl.arange($(lanes))
    for r12_group in range($(3)) {
      r12_left = tl.load($(input) + (((r12_group % $(3)) * $(inputBlock square)) + ((r12_row[:, None] % $(136)) * $(inputCols square)) + (r12_lane[None, :] % $(inputCols square))), dtype=tl.bfloat16)
      r12_right = tl.load($(input) + (((r12_group % $(3)) * $(inputBlock square)) + ((r12_col[None, :] % $(136)) * $(inputCols square)) + (r12_lane[:, None] % $(inputCols square))), dtype=tl.bfloat16)
      r12_value = tl.dot(r12_left, r12_right)
      r12_value = r12_value.to(tl.bfloat16)
      tl.store($(output) + ((r12_group * $(18496)) + (r12_row[:, None] * $(136)) + r12_col[None, :]), r12_value)
    }
  })

structure Stage where
  input : RegionName
  output : RegionName
  number : Nat
  square : Bool

def stages : List Stage := [
  ⟨"candidate_vdiv", "candidate_vbmm", 12, Bool.false⟩,
  ⟨"candidate_vwhere", "candidate_vbmm_1", 16, Bool.true⟩,
  ⟨"candidate_vbaddbmm", "candidate_vbmm_2", 23, Bool.false⟩,
  ⟨"candidate_vwhere_2", "candidate_vbmm_3", 27, Bool.true⟩,
  ⟨"candidate_vbaddbmm_1", "candidate_vbmm_4", 34, Bool.false⟩,
  ⟨"candidate_vwhere_4", "candidate_vbmm_5", 38, Bool.true⟩,
  ⟨"candidate_vbaddbmm_2", "candidate_vbmm_6", 45, Bool.false⟩,
  ⟨"candidate_vwhere_6", "candidate_vbmm_7", 49, Bool.true⟩,
  ⟨"candidate_vbaddbmm_3", "candidate_vbmm_8", 56, Bool.false⟩,
  ⟨"candidate_vwhere_8", "candidate_vbmm_9", 60, Bool.true⟩]

def stageCode (i : Fin stages.length) : ComputeKernel :=
  let entry := stages[i]
  code ("r" ++ toString entry.number) entry.input entry.output entry.square 136 136 (inputCols entry.square)

theorem narrow_source (i : Fin stages.length) :
    (stageCode i).surfaceBody = local_muon_fused_vs_loop.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode i).surfaceBody = local_muon_fused_vs_loop_wide.StageSources.candidateStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices Graph.values

def body (stem : String) (input output : RegionName) (square : Bool) (rows cols lanes : Nat) : List ComputeStmt :=
  match (code stem input output square rows cols lanes).surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ statements) => statements
  | _ => []

theorem split (stem : String) (input output : RegionName) (square : Bool) (rows cols lanes : Nat) :
    (code stem input output square rows cols lanes).surfaceBody =
      (MatrixAxes.source stem rows cols lanes).surfaceBody ++
        [.forRangeDyn (stem ++ "_group") (.constNat 0) (.constNat 3) (.constNat 1)
          (body stem input output square rows cols lanes)] := rfl

private theorem dot_supported (rest : Algebra Word) (p : Option ComputeDType)
    {rows cols lanes : Nat} (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols]) :
    (model rest).dotTyped p .bf16 .bf16 .fp32 {} (batch := []) a b =
      some (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 [] a b) :=
  Graph.supported (scalarModel rest) p .bf16 .bf16 (Or.inl ⟨rfl,rfl⟩)
    (batch := []) (m := rows) (k := lanes) (n := cols) a b

def executeBody (rest : Algebra Word) (stem : String) (input output : RegionName) (square : Bool)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group)) :
    {t : State Word // run (model rest) (body stem input output square rows cols lanes) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, reg, dot_supported]
  try rfl

theorem safeBody (rest : Algebra Word) (stem : String) (input output : RegionName) (square : Bool)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group))
    (b : RegionName → Nat) (rowFit : rows ≤ 136) (colFit : cols ≤ 136) (groupFit : group < 3)
    (inputFit : inputLimit square ≤ b input) (outputFit : 55488 ≤ b output) :
    Safety.traceSafeList (model rest) b (body stem input output square rows cols lanes) s := by
  simp [body, code, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    axes.row, axes.col, axes.lane, reg, dot_supported,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  cases square <;> simp [inputLimit, inputBlock, inputCols] at inputFit ⊢
  all_goals repeat' constructor
  all_goals
    try intro a
    try intro b
    try have row := a.isLt
    try have col := b.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) inputFit
    | exact Nat.lt_of_lt_of_le (by omega) outputFit

def address (group : Nat) {rows cols : Nat} (i : TileIndex [rows,cols]) : Nat :=
  group * 18496 + i.1.val * 136 + i.2.1.val

private theorem address_injective (group : Nat) {rows cols : Nat} (fit : cols ≤ 136) :
    Function.Injective (@address group rows cols) := by
  intro i j same
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private def leftTile (input : RegionName) (s : State Word) (square : Bool) (group rows lanes : Nat) :
    Values Word .bf16 [rows,lanes] :=
  fun i => (s.mem input (group % 3 * inputBlock square + i.1.val % 136 * inputCols square + i.2.1.val % inputCols square)).read .bf16

private def rightTile (input : RegionName) (s : State Word) (square : Bool) (group lanes cols : Nat) :
    Values Word .bf16 [lanes,cols] :=
  fun i => (s.mem input (group % 3 * inputBlock square + i.2.1.val % 136 * inputCols square + i.1.val % inputCols square)).read .bf16

private theorem read_zero_dot (rest : Algebra Word) (input : RegionName) (s : State Word)
    (square : Bool) (group rows cols lanes : Nat) (word : FP.Value .bf16)
    (cells : ∀ i < inputLimit square, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 word) (to32 word) = zero32) :
    Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
      (leftTile input s square group rows lanes) (rightTile input s square group lanes cols) =
      (fun _ => store32 zero32) := by
  have result := dot_zero rest (some .fp32) (leftTile input s square group rows lanes)
    (rightTile input s square group lanes cols)
  have zeroProducts (i : Fin rows) (j : Fin cols) (k : Fin lanes) :
      FP.mul .ieeeValue (to32 (leftTile input s square group rows lanes (i,k,PUnit.unit)).bf)
        (to32 (rightTile input s square group lanes cols (k,j,PUnit.unit)).bf) = zero32 := by
    unfold leftTile rightTile
    cases square <;> rw [cells _ (by simp [inputLimit, inputBlock, inputCols]; omega),
      cells _ (by simp [inputLimit, inputBlock, inputCols]; omega)]
    all_goals simpa only [Cell.read_same] using small
  exact Option.some.inj
    ((dot_supported rest (some .fp32) (leftTile input s square group rows lanes)
      (rightTile input s square group lanes cols)).symm.trans (result zeroProducts))

theorem wordsBody (rest : Algebra Word) (stem : String) (input output : RegionName) (square : Bool)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group))
    (colFit : cols ≤ 136) (word : FP.Value .bf16)
    (cells : ∀ i < inputLimit square, s.mem input i = Cell.mk .bf16 (store16 word))
    (small : FP.mul .ieeeValue (to32 word) (to32 word) = zero32) :
    ∀ i : TileIndex [rows,cols],
      (executeBody rest stem input output square rows cols lanes group s axes reg).val.mem output (address group i) =
        Cell.mk .bf16 (store16 zero16) := by
  intro i
  simp only [executeBody]
  erw [State.scatter_readback output (address group) _ _ i (address_injective group colFit)]
  change Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
    (Graph.values (Graph.scalar (scalarModel rest)) .bf16 .bf16 []
      (leftTile input s square group rows lanes) (rightTile input s square group lanes cols) i)) = _
  rw [read_zero_dot rest input s square group rows cols lanes word cells small]
  change Cell.mk .bf16 (store16 (to16 zero32)) = _
  rw [show to16 zero32 = zero16 from by decide +kernel]

theorem frameBody (rest : Algebra Word) (stem : String) (input output : RegionName) (square : Bool)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group)) (r : RegionName) (off : Nat)
    (outside : r ≠ output ∨ ∀ i : TileIndex [rows,cols], off ≠ address group i) :
    (executeBody rest stem input output square rows cols lanes group s axes reg).val.mem r off = s.mem r off := by
  simp only [executeBody]
  exact State.scatter_frame output (address group) _ _ r off (outside.imp_right fun h i _ => h i) _

theorem preservedAxes (rest : Algebra Word) (stem : String) (input output : RegionName) (square : Bool)
    (rows cols lanes group : Nat) (s : State Word) (axes : MatrixAxes.Ready stem rows cols lanes s)
    (reg : s.regs .nat [] (stem ++ "_group") = some (fun _ => group)) :
    MatrixAxes.Ready stem rows cols lanes (executeBody rest stem input output square rows cols lanes group s axes reg).val := by
  constructor <;> simp [executeBody, State.setReg, State.scatter_regs, axes.row, axes.col, axes.lane]

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean split
#axiomsClean safeBody
#axiomsClean wordsBody
#axiomsClean frameBody
#axiomsClean preservedAxes

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateGram
