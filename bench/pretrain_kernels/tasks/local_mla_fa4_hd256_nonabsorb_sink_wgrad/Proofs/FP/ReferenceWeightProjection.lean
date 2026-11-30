import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WeightProjectionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightProjection
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

def code (rows cols : Nat) : ComputeKernel :=
  let vcat_5 : RegionName := "vcat_5"
  let vto_copy_22 : RegionName := "vto_copy_22"
  let vmm_6 : RegionName := "vmm_6"
  triton {
    r73_row = tl.arange($(rows))
    r73_col = tl.arange($(cols))
    r73_lane = tl.arange($(256))
    r73_left = tl.load($(vcat_5) + ((((((r73_lane[None, :] * $(3584)) + r73_row[:, None]) / $(458752)) % $(2)) * $(458752)) + (((((((((r73_lane[None, :] * $(3584)) + r73_row[:, None]) / $(458752)) % $(2)) * $(458752)) + (((((r73_lane[None, :] * $(3584)) + r73_row[:, None]) / $(3584)) % $(128)) * $(3584)) + (((r73_lane[None, :] * $(3584)) + r73_row[:, None]) % $(3584))) / $(448)) % $(8)) * $(57344)) + (((((r73_lane[None, :] * $(3584)) + r73_row[:, None]) / $(3584)) % $(128)) * $(448)) + (((((((r73_lane[None, :] * $(3584)) + r73_row[:, None]) / $(458752)) % $(2)) * $(458752)) + (((((r73_lane[None, :] * $(3584)) + r73_row[:, None]) / $(3584)) % $(128)) * $(3584)) + (((r73_lane[None, :] * $(3584)) + r73_row[:, None]) % $(3584))) % $(448))), dtype=tl.bfloat16)
    r73_right = tl.load($(vto_copy_22) + ((((((r73_lane[:, None] * $(256)) + r73_col[None, :]) / $(32768)) % $(2)) * $(32768)) + (((((r73_lane[:, None] * $(256)) + r73_col[None, :]) / $(256)) % $(128)) * $(256)) + (((r73_lane[:, None] * $(256)) + r73_col[None, :]) % $(256))), dtype=tl.bfloat16)
    r73_value = tl.dot(r73_left, r73_right)
    r73_value = r73_value.to(tl.bfloat16)
    tl.store($(vmm_6) + ((r73_row[:, None] * $(256)) + r73_col[None, :]), r73_value)
  }

theorem code_exact :  (code 3584 256).surfaceBody = (Kernels.original.surfaceBody.drop 388).take 8 := rfl

def axesCode (rows cols : Nat) := (code rows cols).surfaceBody.take 3

def bodyCode (rows cols : Nat) := (code rows cols).surfaceBody.drop 3

theorem partition (rows cols : Nat) :
    (code rows cols).surfaceBody = axesCode rows cols ++ bodyCode rows cols := by
  exact (List.take_append_drop 3 _).symm

structure Axes (rows cols : Nat) (s : State Word) : Prop where
  row : s.regs .nat [rows] "r73_row"=some (fun i=>i.1.val)
  col : s.regs .nat [cols] "r73_col"=some (fun i=>i.1.val)
  reduction : s.regs .nat [256] "r73_lane"=some (fun i=>i.1.val)

def prepare (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (axesCode rows cols) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load]
  try rfl

theorem prepare_mem (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare rest rows cols s).val.mem = s.mem := by
  unfold prepare
  rfl

theorem axes_ready (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    Axes rows cols (prepare rest rows cols s).val := by
  constructor <;> simp [prepare,State.setReg]

theorem prepare_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word) (b : RegionName→Nat) :
    Safety.traceSafeList (model rest) b (axesCode rows cols) s := by
  simp [axesCode,code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,supported16,supported32,supportedUntyped,canonical_fp32_load,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

open WeightProjectionInput (leftCode leftWords left_read left_safe rightCode rightWords right_read right_safe)

private def loadCode (rows cols : Nat) : List ComputeStmt := [leftCode rows, rightCode cols]
private def tailCode (rows cols : Nat) : List ComputeStmt := (bodyCode rows cols).drop 2

private theorem split_body (rows cols : Nat) :
    loadCode rows cols ++ tailCode rows cols = bodyCode rows cols := rfl

private def withLeft (rows : Nat) (s : State Word) : State Word :=
  s.setReg "r73_left" .bf16 [rows, 256] (leftWords rows s)

def loaded (rows cols : Nat) (s : State Word) : State Word :=
  (withLeft rows s).setReg "r73_right" .bf16 [256, cols] (rightWords cols s)

private theorem read_left (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    step (model M) (leftCode rows) s = some (withLeft rows s) :=
  left_read (model M) rows s axes.row axes.reduction

private theorem read_right (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    step (model M) (rightCode cols) (withLeft rows s) = some (loaded rows cols s) := by
  have col : (withLeft rows s).regs .nat [cols] "r73_col" = some (fun i => i.1.val) := by
    simp [withLeft, State.setReg, axes.col]
  have reduction : (withLeft rows s).regs .nat [256] "r73_lane" = some (fun i => i.1.val) := by
    simp [withLeft, State.setReg, axes.reduction]
  exact right_read (model M) cols (withLeft rows s) col reduction

private theorem run_loads (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    run (model M) (loadCode rows cols) s = some (loaded rows cols s) := by
  rw [loadCode, run, read_left M rows cols s axes]
  change run (model M) [rightCode cols] (withLeft rows s) = _
  rw [run, read_right M rows cols s axes]
  change run (model M) [] (loaded rows cols s) = _
  rw [run]

private theorem load_safety (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName → Nat) (source0 : 917504 ≤ b "vcat_5") (source1 : 65536 ≤ b "vto_copy_22") :
    Trace (model M) b (loadCode rows cols) s (loaded rows cols s) := by
  have rightCol : (withLeft rows s).regs .nat [cols] "r73_col" = some (fun i => i.1.val) := by
    simp [withLeft, State.setReg, axes.col]
  have rightLane : (withLeft rows s).regs .nat [256] "r73_lane" = some (fun i => i.1.val) := by
    simp [withLeft, State.setReg, axes.reduction]
  constructor
  · exact run_loads M rows cols s axes
  · rw [loadCode, Safety.traceSafeList_cons]
    refine ⟨left_safe (model M) b rows s axes.row axes.reduction source0, fun t stepped => ?_⟩
    rw [read_left M rows cols s axes] at stepped
    obtain rfl := Option.some.inj stepped
    rw [Safety.traceSafeList_cons]
    exact ⟨right_safe (model M) b cols _ rightCol rightLane source1,
      fun state _ => Safety.traceSafeList_nil _ _ state⟩

def finish (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (row : s.regs .nat [rows] "r73_row" = some (fun i => i.1.val))
    (col : s.regs .nat [cols] "r73_col" = some (fun i => i.1.val))
    (left : Values Word .bf16 [rows, 256]) (right : Values Word .bf16 [256, cols])
    (readLeft : s.regs .bf16 [rows, 256] "r73_left" = some left)
    (readRight : s.regs .bf16 [256, cols] "r73_right" = some right) :
    {t : State Word // run (model rest) (tailCode rows cols) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [tailCode, bodyCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, row, col, readLeft, readRight]
  try rfl

private theorem finish_safe (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (row : s.regs .nat [rows] "r73_row" = some (fun i => i.1.val))
    (col : s.regs .nat [cols] "r73_col" = some (fun i => i.1.val))
    (left : Values Word .bf16 [rows, 256]) (right : Values Word .bf16 [256, cols])
    (readLeft : s.regs .bf16 [rows, 256] "r73_left" = some left)
    (readRight : s.regs .bf16 [256, cols] "r73_right" = some right)
    (b : RegionName → Nat) (rowsFit : rows ≤ 3584) (colsFit : cols ≤ 256) (write : 917504 ≤ b "vmm_6") :
    Safety.traceSafeList (model rest) b (tailCode rows cols) s := by
  simp [tailCode, bodyCode, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    supported16, supported32, supportedUntyped, canonical_fp32_load, row, col, readLeft, readRight,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | intro j
      have hi := i.isLt
      have hj := j.isLt
      exact Nat.lt_of_lt_of_le (by omega) write
    | have hi := i.1.isLt
      have hj := i.2.1.isLt
      exact Nat.lt_of_lt_of_le (by omega) write

theorem loaded_row {rows cols : Nat} {s : State Word} (axes : Axes rows cols s) :
    (loaded rows cols s).regs .nat [rows] "r73_row" = some (fun i => i.1.val) := by
  simp [loaded, withLeft, State.setReg, axes.row]

theorem loaded_col {rows cols : Nat} {s : State Word} (axes : Axes rows cols s) :
    (loaded rows cols s).regs .nat [cols] "r73_col" = some (fun i => i.1.val) := by
  simp [loaded, withLeft, State.setReg, axes.col]

theorem loaded_left (rows cols : Nat) (s : State Word) :
    (loaded rows cols s).regs .bf16 [rows, 256] "r73_left" = some (leftWords rows s) := by
  simp [loaded, withLeft, State.setReg]

theorem loaded_right (rows cols : Nat) (s : State Word) :
    (loaded rows cols s).regs .bf16 [256, cols] "r73_right" = some (rightWords cols s) := by
  simp [loaded, State.setReg]

attribute [local irreducible] loaded finish in
def evaluate (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    {t : State Word // run (model M) (bodyCode rows cols) s = some t} := by
  let t := finish M rows cols (loaded rows cols s) (loaded_row axes) (loaded_col axes)
    (leftWords rows s) (rightWords cols s) (loaded_left rows cols s) (loaded_right rows cols s)
  refine ⟨t.val, ?_⟩
  have loading := run_loads M rows cols s axes
  rw [← split_body, run_append, loading]
  exact t.property

theorem evaluate_val (rest : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s) :
    (evaluate rest rows cols s axes).val =
      (finish rest rows cols (loaded rows cols s) (loaded_row axes) (loaded_col axes)
        (leftWords rows s) (rightWords cols s) (loaded_left rows cols s) (loaded_right rows cols s)).val := rfl

attribute [local irreducible] loaded finish in
theorem evaluate_safe (M : Algebra Word) (rows cols : Nat) (s : State Word) (axes : Axes rows cols s)
    (b : RegionName → Nat) (rowsFit : rows ≤ 3584) (colsFit : cols ≤ 256)
    (source0 : 917504 ≤ b "vcat_5") (source1 : 65536 ≤ b "vto_copy_22") (out : 917504 ≤ b "vmm_6") :
    Safety.traceSafeList (model M) b (bodyCode rows cols) s := by
  let t := finish M rows cols (loaded rows cols s) (loaded_row axes) (loaded_col axes)
    (leftWords rows s) (rightWords cols s) (loaded_left rows cols s) (loaded_right rows cols s)
  have loadedStep := load_safety M rows cols s axes b source0 source1
  have tail : Trace (model M) b (tailCode rows cols) (loaded rows cols s) t.val :=
    ⟨t.property, finish_safe M rows cols _ (loaded_row axes) (loaded_col axes) _ _
      (loaded_left rows cols s) (loaded_right rows cols s) b rowsFit colsFit out⟩
  have whole : Trace (model M) b (bodyCode rows cols) s t.val :=
    split_body rows cols ▸ loadedStep.concat tail
  exact whole.safe

private abbrev limits := WitnessInput.bounds

attribute [local irreducible] prepare evaluate in
theorem execute_prepared (rest : Algebra Word) (s : State Word) :
    let p := prepare rest 3584 256 s
    let axes := axes_ready rest 3584 256 s
    let t := evaluate rest 3584 256 p.val axes
    Trace (model rest) limits ((Kernels.original.surfaceBody.drop 388).take 8) s t.val := by
  let p := prepare rest 3584 256 s
  let axes := axes_ready rest 3584 256 s
  let t := evaluate rest 3584 256 p.val axes
  have first : Trace (model rest) limits (axesCode 3584 256) s p.val :=
    ⟨p.property, prepare_safe rest 3584 256 s limits⟩
  have second : Trace (model rest) limits (bodyCode 3584 256) p.val t.val :=
    ⟨t.property, evaluate_safe rest 3584 256 p.val axes limits (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have complete : Trace (model rest) limits (code 3584 256).surfaceBody s t.val := by
    rw [partition]
    exact first.concat second
  exact code_exact ▸ complete

attribute [local irreducible] prepare evaluate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 388).take 8) s t :=
  ⟨_, execute_prepared rest s⟩

#axiomsClean code_exact
#axiomsClean evaluate_safe
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightProjection
