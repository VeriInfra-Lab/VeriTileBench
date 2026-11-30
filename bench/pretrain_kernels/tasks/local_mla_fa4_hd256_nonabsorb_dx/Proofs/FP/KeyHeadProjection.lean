import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.FlatMatrixLoad
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.KeyHeadProjection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (from_left)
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
  let vcat_4_ptr : RegionName := "vcat_4"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vmm_6_ptr : RegionName := "vmm_6"
  triton {
    r92_row = tl.arange($(rows))
    r92_col = tl.arange($(cols))
    r92_lane = tl.arange($(3584))
    r92_left = tl.load($(vcat_4_ptr) + ((((((r92_row[:, None] * $(3584)) + r92_lane[None, :]) / $(458752)) % $(2)) * $(458752)) + (((((((((r92_row[:, None] * $(3584)) + r92_lane[None, :]) / $(458752)) % $(2)) * $(458752)) + (((((r92_row[:, None] * $(3584)) + r92_lane[None, :]) / $(3584)) % $(128)) * $(3584)) + (((r92_row[:, None] * $(3584)) + r92_lane[None, :]) % $(3584))) / $(448)) % $(8)) * $(57344)) + (((((r92_row[:, None] * $(3584)) + r92_lane[None, :]) / $(3584)) % $(128)) * $(448)) + (((((((r92_row[:, None] * $(3584)) + r92_lane[None, :]) / $(458752)) % $(2)) * $(458752)) + (((((r92_row[:, None] * $(3584)) + r92_lane[None, :]) / $(3584)) % $(128)) * $(3584)) + (((r92_row[:, None] * $(3584)) + r92_lane[None, :]) % $(3584))) % $(448))), dtype=tl.bfloat16)
    r92_right = tl.load($(vto_copy_5_ptr) + (((r92_lane[:, None] % $(3584)) * $(256)) + (r92_col[None, :] % $(256))), dtype=tl.bfloat16)
    r92_value = tl.dot(r92_left, r92_right)
    r92_value = r92_value.to(tl.bfloat16)
    tl.store($(vmm_6_ptr) + ((r92_row[:, None] * $(256)) + r92_col[None, :]), r92_value)
  }

private abbrev axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3
private abbrev matCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

private structure Axes (rows cols : Nat) (s : State Word) : Prop where
  rows : s.regs .nat [rows] "r92_row" = some (fun i => i.1.val)
  cols : s.regs .nat [cols] "r92_col" = some (fun i => i.1.val)
  lanes : s.regs .nat [3584] "r92_lane" = some (fun i => i.1.val)

private def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (axesCode rows cols) s = some t} := by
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
    Safety.traceSafeList (arithmetic rest) caps (axesCode rows cols) s := by
  simp [axesCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeOp.eq_def]


private def leftPlan : local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.Layout :=
  ⟨"r92_row", "r92_lane", "r92_left", ⟨"vcat_4"⟩,
    (.plus (.plus (.plus (.times (.remainder (.quotient .lane 458752) 2) 458752) (.times (.remainder (.quotient (.plus (.plus (.times (.remainder (.quotient .lane 458752) 2) 458752) (.times (.remainder (.quotient .lane 3584) 128) 3584)) (.remainder .lane 3584)) 448) 8) 57344)) (.times (.remainder (.quotient .lane 3584) 128) 448)) (.remainder (.plus (.plus (.times (.remainder (.quotient .lane 458752) 2) 458752) (.times (.remainder (.quotient .lane 3584) 128) 3584)) (.remainder .lane 3584)) 448))⟩

private def finishCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 4

private theorem mat_split (rows cols : Nat) :
    matCode rows cols = local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.instruction leftPlan rows 3584 :: finishCode rows cols := rfl

private theorem left_address (idx : Nat) : leftPlan.position.evaluate idx < 917504 := by
  change ((((((idx / 458752) % 2) * 458752) + ((((((((idx / 458752) % 2) * 458752) + (((idx / 3584) % 128) * 3584)) + (idx % 3584)) / 448) % 8) * 57344)) + (((idx / 3584) % 128) * 448)) + ((((((idx / 458752) % 2) * 458752) + (((idx / 3584) % 128) * 3584)) + (idx % 3584)) % 448)) < 917504
  have fit (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 458752) + (a2 % 8 * 57344)) + (a3 % 128 * 448)) + a4 % 448) < 917504 := by omega
  exact fit (idx / 458752) ((((((idx / 458752) % 2) * 458752) + (((idx / 3584) % 128) * 3584)) + (idx % 3584)) / 448) (idx / 3584) (((((idx / 458752) % 2) * 458752) + (((idx / 3584) % 128) * 3584)) + (idx % 3584))

private def afterLoad (rows : Nat) (s : State Word) : State Word :=
  s.setReg "r92_left" .bf16 [rows,3584] (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 3584 s)

private theorem loaded_axes (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    Axes rows cols (afterLoad rows s) := by
  constructor
  · simpa [afterLoad, State.setReg] using axes.rows
  · simpa [afterLoad, State.setReg] using axes.cols
  · simpa [afterLoad, State.setReg] using axes.lanes

private theorem loaded_words (rows : Nat) (s : State Word) :
    (afterLoad rows s).regs .bf16 [rows,3584] "r92_left" =
      some (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 3584 s) := by
  simp [afterLoad, State.setReg]

private def finish (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows,3584]) (loaded : s.regs .bf16 [rows,3584] "r92_left" = some lhs) :
    {t : State Word // run (arithmetic rest) (finishCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, loaded]
  try rfl

private theorem finish_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows,3584]) (loaded : s.regs .bf16 [rows,3584] "r92_left" = some lhs)
    (rh : rows ≤ 256) (ch : cols ≤ 256)
    (right : 917504 ≤ caps "vto_copy_5")
    (out : 65536 ≤ caps "vmm_6") :
    Safety.traceSafeList (arithmetic rest) caps (finishCode rows cols) s := by
  simp [finishCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, axes.rows, axes.cols, axes.lanes, loaded,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | refine Nat.lt_of_lt_of_le ?_ right
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ out
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private def evaluate (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (arithmetic rest) (matCode rows cols) s = some t} := by
  let later := finish rest rows cols (afterLoad rows s) (loaded_axes rows cols s axes)
    (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 3584 s) (loaded_words rows s)
  refine ⟨later.val, ?_⟩
  rw [mat_split, run, local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.read (arithmetic rest) leftPlan rows 3584 s axes.rows axes.lanes]
  change run (arithmetic rest) (finishCode rows cols) (afterLoad rows s) = some later.val
  exact later.property

private theorem safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rh : rows ≤ 256) (ch : cols ≤ 256)
    (left : 917504 ≤ caps "vcat_4") (right : 917504 ≤ caps "vto_copy_5")
    (out : 65536 ≤ caps "vmm_6") :
    Safety.traceSafeList (arithmetic rest) caps (matCode rows cols) s := by
  rw [mat_split]
  apply Safety.traceSafeList_cons_of_step (t := afterLoad rows s)
  · exact local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.safe (arithmetic rest) leftPlan rows 3584 s caps axes.rows axes.lanes
      (fun i => (left_address i).trans_le left)
  · exact local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.read (arithmetic rest) leftPlan rows 3584 s axes.rows axes.lanes
  · exact finish_safe rest rows cols (afterLoad rows s) (loaded_axes rows cols s axes)
      (local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.words leftPlan rows 3584 s) (loaded_words rows s) rh ch right out

private theorem source :
    (code 256 256).surfaceBody = (Kernels.original.surfaceBody.drop 483).take 8 := rfl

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
    (fit : cols ≤ 256) (s : State Word) (axes : Axes rows cols s) (input : s.mem "vcat_4" 0 = nan) :
    (evaluate rest rows cols s axes).val.mem "vmm_6" 0 = nan := by
  let firstCell : TileIndex [rows, cols] := (⟨0,r⟩,⟨0,c⟩,PUnit.unit)
  simp only [evaluate, finish]
  have zero : address firstCell = 0 := rfl
  change _ = nan
  rw [← zero]
  erw [State.scatter_readback "vmm_6" (@address rows cols) _ _ firstCell (injective rows cols fit)]
  apply from_left (withBf16Sums (primitive (withKeyWidth rest))) _ _ firstCell (0 : Fin 3584)
  rw [local_mla_fa4_hd256_absorb_dx.FlatMatrixLoad.read_cell]
  change (s.mem "vcat_4" (leftPlan.position.evaluate 0)).read .bf16 = _
  rw [show leftPlan.position.evaluate 0 = 0 by decide +kernel, input, read_bf]

attribute [local irreducible] evaluate prepare Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : s.mem "vcat_4" 0 = nan) :
    ∃ t, Trace (arithmetic rest) caps ((Kernels.original.surfaceBody.drop 483).take 8) s t ∧ t.mem "vmm_6" 0 = nan := by
  let a := prepare rest 256 256 s
  let axes := prepared rest 256 256 s
  let t := evaluate rest 256 256 a.val axes
  have addresses : Trace (arithmetic rest) caps (axesCode 256 256) s a.val :=
    ⟨a.property, prepare_safe rest 256 256 s⟩
  have dot : Trace (arithmetic rest) caps (matCode 256 256) a.val t.val :=
    ⟨t.property, safe rest 256 256 a.val axes (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have checked : Trace (arithmetic rest) caps (code 256 256).surfaceBody s t.val :=
    List.take_append_drop 3 (code 256 256).surfaceBody ▸ addresses.concat dot
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have before : a.val.mem "vcat_4" 0 = nan :=
    (congrFun (congrFun same "vcat_4") 0).trans input
  exact ⟨t.val, pin checked source, word rest 256 256 (by decide) (by decide) (by decide) a.val axes before⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.KeyHeadProjection
