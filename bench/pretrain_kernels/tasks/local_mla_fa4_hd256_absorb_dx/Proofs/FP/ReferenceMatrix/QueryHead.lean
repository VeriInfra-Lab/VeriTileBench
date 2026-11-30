import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.FlatMatrixLoad
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.QueryHead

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
  let vcat_5_ptr : RegionName := "vcat_5"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vmm_8_ptr : RegionName := "vmm_8"
  triton {
    r109_row = tl.arange($(rows))
    r109_col = tl.arange($(cols))
    r109_lane = tl.arange($(2048))
    r109_left = tl.load($(vcat_5_ptr) + ((((((r109_row[:, None] * $(2048)) + r109_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((((((r109_row[:, None] * $(2048)) + r109_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((r109_row[:, None] * $(2048)) + r109_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r109_row[:, None] * $(2048)) + r109_lane[None, :]) % $(2048))) / $(256)) % $(8)) * $(32768)) + (((((r109_row[:, None] * $(2048)) + r109_lane[None, :]) / $(2048)) % $(128)) * $(256)) + (((((((r109_row[:, None] * $(2048)) + r109_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + (((((r109_row[:, None] * $(2048)) + r109_lane[None, :]) / $(2048)) % $(128)) * $(2048)) + (((r109_row[:, None] * $(2048)) + r109_lane[None, :]) % $(2048))) % $(256))), dtype=tl.bfloat16)
    r109_right = tl.load($(vto_copy_2_ptr) + (((r109_lane[:, None] % $(2048)) * $(256)) + (r109_col[None, :] % $(256))), dtype=tl.bfloat16)
    r109_value = tl.dot(r109_left, r109_right)
    r109_value = r109_value.to(tl.bfloat16)
    tl.store($(vmm_8_ptr) + ((r109_row[:, None] * $(256)) + r109_col[None, :]), r109_value)
  }

private abbrev axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3
private abbrev matCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

private structure Axes (rows cols : Nat) (s : State Word) : Prop where
  rows : s.regs .nat [rows] "r109_row" = some (fun i => i.1.val)
  cols : s.regs .nat [cols] "r109_col" = some (fun i => i.1.val)
  lanes : s.regs .nat [2048] "r109_lane" = some (fun i => i.1.val)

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


private def leftPlan : FlatMatrixLoad.Layout :=
  ⟨"r109_row", "r109_lane", "r109_left", ⟨"vcat_5"⟩,
    (.plus (.plus (.plus (.times (.remainder (.quotient .lane 262144) 2) 262144) (.times (.remainder (.quotient (.plus (.plus (.times (.remainder (.quotient .lane 262144) 2) 262144) (.times (.remainder (.quotient .lane 2048) 128) 2048)) (.remainder .lane 2048)) 256) 8) 32768)) (.times (.remainder (.quotient .lane 2048) 128) 256)) (.remainder (.plus (.plus (.times (.remainder (.quotient .lane 262144) 2) 262144) (.times (.remainder (.quotient .lane 2048) 128) 2048)) (.remainder .lane 2048)) 256))⟩

private def finishCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 4

private theorem mat_split (rows cols : Nat) :
    matCode rows cols = FlatMatrixLoad.instruction leftPlan rows 2048 :: finishCode rows cols := rfl

private theorem left_address (idx : Nat) : leftPlan.position.evaluate idx < 524288 := by
  change ((((((idx / 262144) % 2) * 262144) + ((((((((idx / 262144) % 2) * 262144) + (((idx / 2048) % 128) * 2048)) + (idx % 2048)) / 256) % 8) * 32768)) + (((idx / 2048) % 128) * 256)) + ((((((idx / 262144) % 2) * 262144) + (((idx / 2048) % 128) * 2048)) + (idx % 2048)) % 256)) < 524288
  have fit (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 262144) + (a2 % 8 * 32768)) + (a3 % 128 * 256)) + a4 % 256) < 524288 := by omega
  exact fit (idx / 262144) ((((((idx / 262144) % 2) * 262144) + (((idx / 2048) % 128) * 2048)) + (idx % 2048)) / 256) (idx / 2048) (((((idx / 262144) % 2) * 262144) + (((idx / 2048) % 128) * 2048)) + (idx % 2048))

private def afterLoad (rows : Nat) (s : State Word) : State Word :=
  s.setReg "r109_left" .bf16 [rows,2048] (FlatMatrixLoad.words leftPlan rows 2048 s)

private theorem loaded_axes (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    Axes rows cols (afterLoad rows s) := by
  constructor
  · simpa [afterLoad, State.setReg] using axes.rows
  · simpa [afterLoad, State.setReg] using axes.cols
  · simpa [afterLoad, State.setReg] using axes.lanes

private theorem loaded_words (rows : Nat) (s : State Word) :
    (afterLoad rows s).regs .bf16 [rows,2048] "r109_left" =
      some (FlatMatrixLoad.words leftPlan rows 2048 s) := by
  simp [afterLoad, State.setReg]

private def finish (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (lhs : Values Word .bf16 [rows,2048]) (loaded : s.regs .bf16 [rows,2048] "r109_left" = some lhs) :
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
    (lhs : Values Word .bf16 [rows,2048]) (loaded : s.regs .bf16 [rows,2048] "r109_left" = some lhs)
    (rh : rows ≤ 256) (ch : cols ≤ 256)
    (right : 524288 ≤ caps "vto_copy_2")
    (out : 65536 ≤ caps "vmm_8") :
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
    (FlatMatrixLoad.words leftPlan rows 2048 s) (loaded_words rows s)
  refine ⟨later.val, ?_⟩
  rw [mat_split, run, FlatMatrixLoad.read (arithmetic rest) leftPlan rows 2048 s axes.rows axes.lanes]
  change run (arithmetic rest) (finishCode rows cols) (afterLoad rows s) = some later.val
  exact later.property

private theorem safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (rh : rows ≤ 256) (ch : cols ≤ 256)
    (left : 524288 ≤ caps "vcat_5") (right : 524288 ≤ caps "vto_copy_2")
    (out : 65536 ≤ caps "vmm_8") :
    Safety.traceSafeList (arithmetic rest) caps (matCode rows cols) s := by
  rw [mat_split]
  apply Safety.traceSafeList_cons_of_step (t := afterLoad rows s)
  · exact FlatMatrixLoad.safe (arithmetic rest) leftPlan rows 2048 s caps axes.rows axes.lanes
      (fun i => (left_address i).trans_le left)
  · exact FlatMatrixLoad.read (arithmetic rest) leftPlan rows 2048 s axes.rows axes.lanes
  · exact finish_safe rest rows cols (afterLoad rows s) (loaded_axes rows cols s axes)
      (FlatMatrixLoad.words leftPlan rows 2048 s) (loaded_words rows s) rh ch right out

private theorem source :
    (code 256 256).surfaceBody = (Kernels.original.surfaceBody.drop 575).take 8 := rfl

attribute [local irreducible] evaluate prepare Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)  :
    ∃ t, Trace (arithmetic rest) caps ((Kernels.original.surfaceBody.drop 575).take 8) s t := by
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
  exact ⟨t.val, pin checked source⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.QueryHead
