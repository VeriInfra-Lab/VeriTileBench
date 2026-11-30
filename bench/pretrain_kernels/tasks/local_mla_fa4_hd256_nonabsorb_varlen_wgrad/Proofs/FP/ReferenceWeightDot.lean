import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.MappedOffset
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceWeightDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (from_left)
open VeriTile.Triton.FP.FA4NativeNorm.AddressPlan (Offset)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private abbrev caps := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def code (rows cols : Nat) : ComputeKernel :=
  let vcat_8 : RegionName := "vcat_8"
  let vto_copy_22 : RegionName := "vto_copy_22"
  let vmm_6 : RegionName := "vmm_6"
  triton {
    r89_row = tl.arange($(rows))
    r89_col = tl.arange($(cols))
    r89_lane = tl.arange($(128))
    r89_left = tl.load($(vcat_8) + ((((((((((r89_lane[None, :] * $(3584)) + r89_row[:, None]) / $(3584)) % $(128)) * $(3584)) + (((r89_lane[None, :] * $(3584)) + r89_row[:, None]) % $(3584))) / $(448)) % $(8)) * $(57344)) + (((((r89_lane[None, :] * $(3584)) + r89_row[:, None]) / $(3584)) % $(128)) * $(448)) + (((((((r89_lane[None, :] * $(3584)) + r89_row[:, None]) / $(3584)) % $(128)) * $(3584)) + (((r89_lane[None, :] * $(3584)) + r89_row[:, None]) % $(3584))) % $(448))), dtype=tl.bfloat16)
    r89_right = tl.load($(vto_copy_22) + ((((((r89_lane[:, None] * $(256)) + r89_col[None, :]) / $(256)) % $(128)) * $(256)) + (((r89_lane[:, None] * $(256)) + r89_col[None, :]) % $(256))), dtype=tl.bfloat16)
    r89_value = tl.dot(r89_left, r89_right)
    r89_value = r89_value.to(tl.bfloat16)
    tl.store($(vmm_6) + ((r89_row[:, None] * $(256)) + r89_col[None, :]), r89_value)
  }

private abbrev axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3
private abbrev matCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

private structure Axes (rows cols : Nat) (s : State Word) : Prop where
  rows : s.regs .nat [rows] "r89_row" = some (fun i => i.1.val)
  cols : s.regs .nat [cols] "r89_col" = some (fun i => i.1.val)
  lanes : s.regs .nat [128] "r89_lane" = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (axesCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load]
  try rfl

private theorem prepared (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare, State.setReg]

private theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Safety.traceSafeList (backend rest) caps (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeOp.eq_def]


private def leftGrid (rows : Nat) : Op .nat [rows, 128] :=
  .add .nat (.consL (.consR .nil))
    (.mul .nat .scalarR (.expandDim ⟨0, by simp⟩ (.ref .nat [128] "r89_lane")) (.constNat 3584))
    (.expandDim ⟨1, by simp⟩ (.ref .nat [rows] "r89_row"))

private def offset : Offset :=
  let e : Offset := .plus (.times (.remainder (.quotient .lane 3584) 128) 3584) (.remainder .lane 3584)
  .plus (.plus (.times (.remainder (.quotient e 448) 8) 57344)
    (.times (.remainder (.quotient .lane 3584) 128) 448)) (.remainder e 448)

private def indices {rows : Nat} (i : TileIndex [rows, 128]) : Nat :=
  i.2.1.val * 3584 + i.1.val

private def leftInstruction (rows : Nat) : ComputeStmt :=
  .assign .bf16 [rows, 128] "r89_left" (.alg (MappedOffset.load ⟨"vcat_8"⟩ (leftGrid rows) offset))

private abbrev finishCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 4

private theorem partitionMat (rows cols : Nat) :
    matCode rows cols = leftInstruction rows :: finishCode rows cols := rfl

private theorem gridValue (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    evalOp (backend rest) none (leftGrid rows) s = some (@indices rows) := by
  simp [leftGrid, evalOp_unfold, axes.rows, axes.lanes, numeric, bop, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, indices] <;> rfl

private def leftWords (rows : Nat) (s : State Word) : Values Word .bf16 [rows, 128] :=
  fun i => (s.mem "vcat_8" (offset.evaluate (indices i))).read .bf16

private def afterLoad (rows : Nat) (s : State Word) : State Word :=
  s.setReg "r89_left" .bf16 [rows, 128] (leftWords rows s)

private theorem loadValue (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    step (backend rest) (leftInstruction rows) s = some (afterLoad rows s) := by
  simp only [leftInstruction, step, evalExpr, MappedOffset.load_eval (backend rest) none s ⟨"vcat_8"⟩
    (leftGrid rows) _ (gridValue rest rows cols s axes) offset, Option.bind_some]
  rfl

private theorem loadSafe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (bound : 458752 ≤ caps "vcat_8") : Safety.stepSafe (backend rest) caps (leftInstruction rows) s := by
  simp only [leftInstruction, Safety.stepSafe, Safety.safeExpr]
  refine MappedOffset.load_safe (backend rest) none s caps ⟨"vcat_8"⟩ (leftGrid rows) _
    (gridValue rest rows cols s axes) (by simp [leftGrid, Safety.safeOp.eq_def]) offset ?_
  intro i
  apply Nat.lt_of_lt_of_le _ bound
  let raw := indices i
  let e := raw / 3584 % 128 * 3584 + raw % 3584
  change e / 448 % 8 * 57344 + raw / 3584 % 128 * 448 + e % 448 < 458752
  omega

private theorem loadedAxes (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    Axes rows cols (afterLoad rows s) := by
  constructor
  · simpa [afterLoad, State.setReg] using axes.rows
  · simpa [afterLoad, State.setReg] using axes.cols
  · simpa [afterLoad, State.setReg] using axes.lanes

private theorem loadedWords (rows : Nat) (s : State Word) :
    (afterLoad rows s).regs .bf16 [rows, 128] "r89_left" = some (leftWords rows s) := by
  simp [afterLoad, State.setReg]

private def finish (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows, 128]) (load : s.regs .bf16 [rows, 128] "r89_left" = some lhs) :
    {t : State Word // run (backend rest) (finishCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, load]
  try rfl

private theorem finishSafe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows, 128]) (load : s.regs .bf16 [rows, 128] "r89_left" = some lhs)
    (rh : rows ≤ 3584) (ch : cols ≤ 256)
    (right : 32768 ≤ caps "vto_copy_22")
    (out : 917504 ≤ caps "vmm_6") :
    Safety.traceSafeList (backend rest) caps (finishCode rows cols) s := by
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, load,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    intro j
    have hi := i.isLt
    have hj := j.isLt
    first
    | exact Nat.lt_of_lt_of_le (by omega) right
    | exact Nat.lt_of_lt_of_le (by omega) out

private def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (backend rest) (matCode rows cols) s = some t} := by
  let process := finish rest rows cols (afterLoad rows s) (loadedAxes rows cols s axes)
    (leftWords rows s) (loadedWords rows s)
  refine ⟨process.val, ?_⟩
  rw [partitionMat, run, loadValue rest rows cols s axes]
  exact process.property

private theorem safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rh : rows ≤ 3584) (ch : cols ≤ 256)
    (left : 458752 ≤ caps "vcat_8") (right : 32768 ≤ caps "vto_copy_22")
    (out : 917504 ≤ caps "vmm_6") :
    Safety.traceSafeList (backend rest) caps (matCode rows cols) s := by
  rw [partitionMat]
  apply Safety.traceSafeList_cons_of_step (t := afterLoad rows s)
  · exact loadSafe rest rows cols s axes left
  · exact loadValue rest rows cols s axes
  · exact finishSafe rest rows cols (afterLoad rows s) (loadedAxes rows cols s axes)
      (leftWords rows s) (loadedWords rows s) rh ch right out

private theorem source :
    (code 3584 256).surfaceBody = (Kernels.original.surfaceBody.drop 461).take 8 := rfl

private def address {rows cols : Nat} (i : TileIndex [rows, cols]) : Nat :=
  i.1.val * 256 + i.2.1.val

private theorem injective (rows cols : Nat) (fit : cols ≤ 256) :
    Function.Injective (@address rows cols) := by
  intro i j same
  have a := i.2.1.isLt
  have b := j.2.1.isLt
  unfold address at same
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem word (rest : Algebra Word) (rows cols : Nat) (r : 0 < rows) (c : 0 < cols)
    (fit : cols ≤ 256) (s : State Word) (axes : Axes rows cols s) (input : s.mem "vcat_8" 0 = nan) :
    (evaluate rest rows cols s axes).val.mem "vmm_6" 0 = nan := by
  let firstCell : TileIndex [rows, cols] := (⟨0,r⟩,⟨0,c⟩,PUnit.unit)
  simp only [evaluate, finish]
  have zero : address firstCell = 0 := rfl
  change _ = nan
  rw [← zero]
  erw [State.scatter_readback "vmm_6" (@address rows cols) _ _ firstCell (injective rows cols fit)]
  apply from_left (primitive rest) _ _ firstCell (0 : Fin 128)
  unfold leftWords
  have firstRead : offset.evaluate (indices (firstCell.1, (0 : Fin 128), PUnit.unit)) = 0 := by
    change offset.evaluate 0 = 0
    decide +kernel
  rw [firstRead, input, read_bf]

private theorem prepare_memory (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare rest rows cols s).val.mem = s.mem := by
  unfold prepare
  rfl

attribute [local irreducible] evaluate prepare in
private theorem executeAt (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (row : 0 < rows) (col : 0 < cols) (rowsFit : rows ≤ 3584) (colsFit : cols ≤ 256)
    (input : s.mem "vcat_8" 0 = nan) :
    ∃ t, Trace (backend rest) caps (code rows cols).surfaceBody s t ∧ t.mem "vmm_6" 0 = nan := by
  let a := prepare rest rows cols s
  let axes := prepared rest rows cols s
  let t := evaluate rest rows cols a.val axes
  have addresses : Trace (backend rest) caps (axesCode rows cols) s a.val :=
    ⟨a.property, prepare_safe rest rows cols s⟩
  have dot : Trace (backend rest) caps (matCode rows cols) a.val t.val :=
    ⟨t.property, safe rest rows cols a.val axes rowsFit colsFit
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have checked : Trace (backend rest) caps (code rows cols).surfaceBody s t.val :=
    List.take_append_drop 3 (code rows cols).surfaceBody ▸ addresses.concat dot
  have before : a.val.mem "vcat_8" 0 = nan :=
    (congrFun (congrFun (prepare_memory rest rows cols s) "vcat_8") 0).trans input
  exact ⟨t.val, checked, word rest rows cols row col colsFit a.val axes before⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : s.mem "vcat_8" 0 = nan) :
    ∃ t, Trace (backend rest) caps ((Kernels.original.surfaceBody.drop 461).take 8) s t ∧ t.mem "vmm_6" 0 = nan := by
  obtain ⟨t, ran, observed⟩ := executeAt rest 3584 256 s (by decide) (by decide) (Nat.le_refl _) (Nat.le_refl _) input
  exact ⟨t, pin ran source, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceWeightDot
