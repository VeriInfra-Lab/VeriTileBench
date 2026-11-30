import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.AddressPlan

namespace VeriTile.Triton.FP.FA4NativeNorm.HeadCopyHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 950000
set_option pp.maxSteps 435
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def copyWidth (rows : Nat) (input out : RegionName) : ComputeKernel :=
  let input0_ptr : RegionName := input
  let vto_copy_ptr : RegionName := out
  triton {
    r0_z = tl.arange($(rows))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(67108864)) % $(2)) * $(67108864)) + (((r0_z / $(16384)) % $(4096)) * $(16384)) + (((((((r0_z / $(67108864)) % $(2)) * $(67108864)) + (((r0_z / $(16384)) % $(4096)) * $(16384)) + (r0_z % $(16384))) / $(2048)) % $(8)) * $(2048)) + (((((r0_z / $(67108864)) % $(2)) * $(67108864)) + (((r0_z / $(16384)) % $(4096)) * $(16384)) + (r0_z % $(16384))) % $(2048))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

private def laneCode (rows : Nat) := (copyWidth rows "input0" "vto_copy").surfaceBody.take 1
private def readCode (rows : Nat) (input : RegionName) :=
  ((copyWidth rows input "vto_copy").surfaceBody.drop 1).take 1
private def writeCode (rows : Nat) (out : RegionName) :=
  (copyWidth rows "input0" out).surfaceBody.drop 2

private theorem split_code (rows : Nat) (input out : RegionName) :
    (copyWidth rows input out).surfaceBody = laneCode rows ++ (readCode rows input ++ writeCode rows out) := rfl

private def axisPrepare {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) :
    {t : State α // run M (laneCode rows) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [laneCode,copyWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg]
  rfl

private theorem axisReady {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) :
    (axisPrepare M rows s).val.regs .nat [rows] "r0_z" = some (fun i => i.1.val) := by
  simp [axisPrepare,State.setReg]

private theorem axisSafe {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) (bounds : RegionName → Nat) :
    Safety.traceSafeList M bounds (laneCode rows) s := by
  simp [laneCode,copyWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeOp.eq_def,
    Safety.safeMask,Safety.safeAddress,Safety.safeCompute]

#axiomsClean axisPrepare
#axiomsClean axisReady
#axiomsClean axisSafe

private def inputIndex := AddressPlan.headPermuted 67108864 16384 8

private theorem input_index (i : Nat) : inputIndex.evaluate i = i % 134217728 :=
  AddressPlan.headPermuted8_eval i

private def readOffset (rows : Nat) (input : RegionName) : Op .bf16 [rows] :=
  AddressPlan.load rows "r0_z" (Region.cast input) inputIndex

private theorem exact_read_code (rows : Nat) (input : RegionName) :
    readCode rows input = [.assign .bf16 [rows] "r0_value" (.alg (readOffset rows input))] := rfl

private def readValues {α : Type} [Inhabited α] (rows : Nat) (s : State α) (input : RegionName) : Values α .bf16 [rows] :=
  fun i => (s.mem input (i.1.val % 134217728)).read .bf16

private def loadedState {α : Type} [Inhabited α] (rows : Nat) (s : State α) (input : RegionName) :=
  s.setReg "r0_value" .bf16 [rows] (readValues rows s input)

private theorem read_eval {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) (input : RegionName)
    (ready : s.regs .nat [rows] "r0_z" = some (fun i => i.1.val)) :
    evalExpr M (.alg (readOffset rows input)) s = some (readValues rows s input) := by
  rw [evalExpr.eq_def]
  change FP.Structural.evalOp M none (AddressPlan.load rows "r0_z" (Region.cast input) inputIndex) s = _
  rw [AddressPlan.load_eval M none rows "r0_z" s _ ready _ inputIndex]
  simp only [input_index, readValues, Region.cast_cast, Region.cast_id]
  rfl

private theorem loaded_trace {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) (input : RegionName)
    (ready : s.regs .nat [rows] "r0_z" = some (fun i => i.1.val))
    (bounds : RegionName → Nat) (inputBound : 134217728 ≤ bounds input) :
    Trace M bounds (readCode rows input) s (loadedState rows s input) := by
  rw [exact_read_code]
  constructor
  · simp only [run, step, read_eval M rows s input ready, Option.bind_some, loadedState]
    rfl
  · rw [Safety.traceSafeList_cons]
    refine ⟨?_, fun t _ => Safety.traceSafeList_nil M bounds t⟩
    rw [Safety.stepSafe.eq_def]
    change Safety.safeExpr M bounds s (.alg (readOffset rows input))
    rw [Safety.safeExpr.eq_def]
    change Safety.safeOp M none bounds s (AddressPlan.load rows "r0_z" (Region.cast input) inputIndex)
    refine AddressPlan.load_safe M none rows "r0_z" s _ ready _ inputIndex bounds ?_
    intro i
    rw [input_index]
    exact (Nat.mod_lt i.1.val (by decide)).trans_le inputBound

private theorem loaded_lane {α : Type} [Inhabited α] (rows : Nat) (s : State α) (input : RegionName) :
    (loadedState rows s input).regs .nat [rows] "r0_z" = s.regs .nat [rows] "r0_z" := by
  simp [loadedState, State.setReg]

private theorem loaded_values {α : Type} [Inhabited α] (rows : Nat) (s : State α) (input : RegionName) :
    (loadedState rows s input).regs .bf16 [rows] "r0_value" = some (readValues rows s input) := by
  simp [loadedState, State.setReg]

private def finish {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (out : RegionName) (s : State α)
    (values : Values α .bf16 [rows])
    (laneValues : s.regs .nat [rows] "r0_z" = some (fun i => i.1.val))
    (prepared : s.regs .bf16 [rows] "r0_value" = some values) :
    {t : State α // run M (writeCode rows out) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [writeCode,copyWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    TileShape.axisDim,ofFloat,toFloat,laneValues,prepared]
  rfl

private theorem finish_safe {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (out : RegionName) (s : State α)
    (values : Values α .bf16 [rows])
    (laneValues : s.regs .nat [rows] "r0_z" = some (fun i => i.1.val))
    (prepared : s.regs .bf16 [rows] "r0_value" = some values)
    (bounds : RegionName → Nat) (fit : rows ≤ bounds out) :
    Safety.traceSafeList M bounds (writeCode rows out) s := by
  simp [writeCode,copyWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    TileShape.axisDim,ofFloat,toFloat,laneValues,prepared,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive]
  exact fun i => i.isLt.trans_le fit

private theorem finish_frame {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (out : RegionName) (s : State α)
    (values : Values α .bf16 [rows])
    (laneValues : s.regs .nat [rows] "r0_z" = some (fun i => i.1.val))
    (prepared : s.regs .bf16 [rows] "r0_value" = some values)
    (r : RegionName) (offset : Nat) (outside : r ≠ out ∨ rows ≤ offset) :
    (finish M rows out s values laneValues prepared).val.mem r offset = s.mem r offset := by
  simp only [finish]
  exact DenseRoundtrip.dense_frame rows out _ _ r offset outside

def writtenCell {α : Type} [Inhabited α] (M : Algebra α) (x : α) : Cell α :=
  Cell.mk .real (M.cast (some .fp32) .bf16 .real x)

private theorem finish_value {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (out : RegionName) (s : State α)
    (values : Values α .bf16 [rows])
    (laneValues : s.regs .nat [rows] "r0_z" = some (fun i => i.1.val))
    (prepared : s.regs .bf16 [rows] "r0_value" = some values) (i : Fin rows) :
    (finish M rows out s values laneValues prepared).val.mem out i.val =
      writtenCell M (values (i,PUnit.unit)) := by
  simp only [finish]
  rw [PointwiseScratch.dense_at rows out _ _ _ i.isLt]
  rfl

private theorem axisFrame {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) :
    (axisPrepare M rows s).val.mem = s.mem := rfl

private theorem originalMemory {α : Type} [Inhabited α] (rows : Nat) (s : State α) (input : RegionName) :
    (loadedState rows s input).mem = s.mem := rfl

attribute [local irreducible] axisPrepare loadedState finish in
theorem copyExecution {α : Type} [Inhabited α] (M : Algebra α) (limits : RegionName → Nat) (rows : Nat) (input out : RegionName)
    (s : State α) (inputBound : 134217728 ≤ limits input) (outBound : rows ≤ limits out) :
    ∃ t, Trace M limits (copyWidth rows input out).surfaceBody s t ∧
      (∀ r offset, r ≠ out ∨ rows ≤ offset → t.mem r offset = s.mem r offset) ∧
      ∀ i : Fin rows,
        t.mem out i.val = writtenCell M ((s.mem input (i.val % 134217728)).read .bf16) := by
  let prepared := (axisPrepare M rows s).val
  let loaded := loadedState rows prepared input
  let values := readValues rows prepared input
  have loadUnchanged : loaded.mem = prepared.mem := originalMemory rows prepared input
  have axisUnchanged : prepared.mem = s.mem := axisFrame M rows s
  have loadedLane : loaded.regs .nat [rows] "r0_z" = some (fun i => i.1.val) :=
    (loaded_lane rows prepared input).trans (axisReady M rows s)
  have loadedValues : loaded.regs .bf16 [rows] "r0_value" = some values := loaded_values rows prepared input
  let result := finish M rows out loaded values loadedLane loadedValues
  have first : Trace M limits (laneCode rows) s prepared :=
    ⟨(axisPrepare M rows s).property, axisSafe M rows s limits⟩
  have middle : Trace M limits (readCode rows input) prepared loaded :=
    loaded_trace M rows prepared input (axisReady M rows s) limits inputBound
  have last : Trace M limits (writeCode rows out) loaded result.val :=
    ⟨result.property, finish_safe M rows out loaded values loadedLane loadedValues limits outBound⟩
  refine ⟨result.val, ?_, ?_, ?_⟩
  · rw [split_code]
    exact first.concat (middle.concat last)
  · intro r offset outside
    have frame := finish_frame M rows out loaded values loadedLane loadedValues r offset outside
    exact frame.trans (congrArg (fun mem : RegionName → Nat → Cell α => mem r offset)
      (loadUnchanged.trans axisUnchanged))
  · intro i
    have stored := finish_value M rows out loaded values loadedLane loadedValues i
    have readback : values (i,PUnit.unit) = (s.mem input (i.val % 134217728)).read .bf16 := by
      dsimp only [values, readValues]
      rw [axisUnchanged]
    exact stored.trans (congrArg (writtenCell M) readback)

#axiomsClean copyExecution
end
end VeriTile.Triton.FP.FA4NativeNorm.HeadCopyHc8
