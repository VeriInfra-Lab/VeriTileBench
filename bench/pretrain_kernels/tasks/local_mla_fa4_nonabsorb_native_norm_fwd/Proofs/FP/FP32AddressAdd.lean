import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.AddressPlan

namespace VeriTile.Triton.FP.FA4NativeNorm.FP32AddressAdd

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open AddressPlan (Offset)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

structure Registers where
  lane : RegName
  value : RegName
  distinct : lane ≠ value

private def axisCode (rows : Nat) (regs : Registers) : List ComputeStmt :=
  [.assign .nat [rows] regs.lane (.alg (.arange rows))]

private def loadPairExpr (rows : Nat) (regs : Registers) (left right : RegionName)
    (leftIndex rightIndex : Offset) : ComputeExpr .real [rows] :=
  .compute (.alg .fp32 (.add .real (.consSame .nil)
    (AddressPlan.load rows regs.lane left leftIndex)
    (AddressPlan.load rows regs.lane right rightIndex)))

private def loadCode (rows : Nat) (regs : Registers) (left right : RegionName)
    (leftIndex rightIndex : Offset) : List ComputeStmt :=
  [.assign .real [rows] regs.value (loadPairExpr rows regs left right leftIndex rightIndex)]

private def finishCode (rows : Nat) (regs : Registers) (out : RegionName) : List ComputeStmt :=
  let value : Op .real [rows] := .ref .real [rows] regs.value
  [.assign .real [rows] regs.value (.compute (.alg .fp32 (.castFloat .real .real value))),
   .assign .real [rows] regs.value (.alg value),
   .store .real [rows] (.region out (.ref .nat [rows] regs.lane)) (.alg value) .none]

def sourceBody (rows : Nat) (regs : Registers) (left right out : RegionName)
    (leftIndex rightIndex : Offset) : List ComputeStmt :=
  axisCode rows regs ++ (loadCode rows regs left right leftIndex rightIndex ++ finishCode rows regs out)

private def axisPrepare {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat)
    (regs : Registers) (s : State α) :
    {t : State α // run M (axisCode rows regs) s = some t} := by
  refine ⟨s.setReg regs.lane .nat [rows] (fun i => i.1.val), ?_⟩
  simp [axisCode,run,step,evalExpr,evalOp_unfold]

private theorem axisReady {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat)
    (regs : Registers) (s : State α) :
    (axisPrepare M rows regs s).val.regs .nat [rows] regs.lane = some (fun i => i.1.val) := by
  simp [axisPrepare, State.setReg]

private theorem axisSafe {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat)
    (regs : Registers) (s : State α) (bounds : RegionName → Nat) :
    Safety.traceSafeList M bounds (axisCode rows regs) s := by
  simp [axisCode,run,step,evalExpr,evalOp_unfold,State.setReg,Safety.traceSafeList,
    Safety.stepSafe,Safety.safeExpr,Safety.safeOp.eq_def]

private def pairValues {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α)
    (left right : RegionName) (leftIndex rightIndex : Offset) : Values α .real [rows] :=
  fun i => M.binary (some .fp32) .real .add
    ((s.mem left (leftIndex.evaluate i.1.val)).read .real)
    ((s.mem right (rightIndex.evaluate i.1.val)).read .real)

private theorem read_eval {α : Type} [Inhabited α] (M : Algebra α)
    (rows : Nat) (regs : Registers) (s : State α) (left right : RegionName)
    (leftIndex rightIndex : Offset)
    (laneValues : s.regs .nat [rows] regs.lane = some (fun i => i.1.val)) :
    evalExpr M (loadPairExpr rows regs left right leftIndex rightIndex) s =
      some (pairValues M rows s left right leftIndex rightIndex) := by
  let lhs := AddressPlan.load rows regs.lane left leftIndex
  let rhs := AddressPlan.load rows regs.lane right rightIndex
  let add := Op.add .real (.consSame .nil) lhs rhs
  rw [loadPairExpr, evalExpr.eq_def]
  change evalComputeOp M (.alg .fp32 add) s = _
  rw [evalComputeOp.eq_def]
  change FP.Structural.evalOp M (some .fp32) add s = _
  rw [evalOp_unfold]
  change (do
    let a ← FP.Structural.evalOp M (some .fp32) lhs s
    let b ← FP.Structural.evalOp M (some .fp32) rhs s
    pure (bop (numeric M (some .fp32) .add .real) (.consSame .nil) a b)) = _
  unfold lhs rhs
  rw [AddressPlan.load_eval M (some .fp32) rows regs.lane s _ laneValues left leftIndex,
      AddressPlan.load_eval M (some .fp32) rows regs.lane s _ laneValues right rightIndex]
  rfl

private theorem read_safe {α : Type} [Inhabited α] (M : Algebra α)
    (rows : Nat) (regs : Registers) (s : State α) (left right : RegionName)
    (leftIndex rightIndex : Offset)
    (laneValues : s.regs .nat [rows] regs.lane = some (fun i => i.1.val))
    (bounds : RegionName → Nat)
    (leftBound : ∀ i : Fin rows, leftIndex.evaluate i.val < bounds left)
    (rightBound : ∀ i : Fin rows, rightIndex.evaluate i.val < bounds right) :
    Safety.safeExpr M bounds s (loadPairExpr rows regs left right leftIndex rightIndex) := by
  let add := Op.add .real (.consSame .nil)
    (AddressPlan.load rows regs.lane left leftIndex) (AddressPlan.load rows regs.lane right rightIndex)
  rw [loadPairExpr, Safety.safeExpr.eq_def]
  change Safety.safeCompute M bounds s (.alg .fp32 add)
  rw [Safety.safeCompute.eq_def]
  change Safety.safeOp M (some .fp32) bounds s add
  rw [Safety.safeOp.eq_def]
  exact ⟨AddressPlan.load_safe M (some .fp32) rows regs.lane s _ laneValues left leftIndex bounds
      (fun i => leftBound i.1),
    AddressPlan.load_safe M (some .fp32) rows regs.lane s _ laneValues right rightIndex bounds
      (fun i => rightBound i.1)⟩

private def loadedState {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (regs : Registers)
    (s : State α) (left right : RegionName) (leftIndex rightIndex : Offset) : State α :=
  s.setReg regs.value .real [rows] (pairValues M rows s left right leftIndex rightIndex)

private theorem loaded_trace {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (regs : Registers)
    (s : State α) (left right : RegionName) (leftIndex rightIndex : Offset)
    (ready : s.regs .nat [rows] regs.lane = some (fun i => i.1.val))
    (bounds : RegionName → Nat)
    (leftBound : ∀ i : Fin rows, leftIndex.evaluate i.val < bounds left)
    (rightBound : ∀ i : Fin rows, rightIndex.evaluate i.val < bounds right) :
    Trace M bounds (loadCode rows regs left right leftIndex rightIndex) s
      (loadedState M rows regs s left right leftIndex rightIndex) := by
  unfold loadCode
  constructor
  · simp only [run,step,read_eval M rows regs s left right leftIndex rightIndex ready,
      Option.bind_some,loadedState]
    rfl
  · rw [Safety.traceSafeList_cons]
    refine ⟨?_, fun t _ => Safety.traceSafeList_nil M bounds t⟩
    rw [Safety.stepSafe.eq_def]
    exact read_safe M rows regs s left right leftIndex rightIndex ready bounds leftBound rightBound

private def finish {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (regs : Registers) (out : RegionName) (s : State α)
    (values : Values α .real [rows])
    (laneValues : s.regs .nat [rows] regs.lane = some (fun i => i.1.val))
    (prepared : s.regs .real [rows] regs.value = some values) :
    {t : State α // run M (finishCode rows regs out) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [finishCode,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    TileShape.axisDim,ofFloat,toFloat,laneValues,prepared,regs.distinct,Ne.symm regs.distinct]
  rfl

private theorem finish_safe {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (regs : Registers) (out : RegionName) (s : State α)
    (values : Values α .real [rows])
    (laneValues : s.regs .nat [rows] regs.lane = some (fun i => i.1.val))
    (prepared : s.regs .real [rows] regs.value = some values)
    (bounds : RegionName → Nat) (fit : rows ≤ bounds out) :
    Safety.traceSafeList M bounds (finishCode rows regs out) s := by
  simp [finishCode,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    TileShape.axisDim,ofFloat,toFloat,laneValues,prepared,regs.distinct,Ne.symm regs.distinct,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive]
  exact fun i => i.isLt.trans_le fit

private theorem finish_frame {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (regs : Registers) (out : RegionName) (s : State α)
    (values : Values α .real [rows])
    (laneValues : s.regs .nat [rows] regs.lane = some (fun i => i.1.val))
    (prepared : s.regs .real [rows] regs.value = some values)
    (r : RegionName) (offset : Nat) (outside : r ≠ out ∨ rows ≤ offset) :
    (finish M rows regs out s values laneValues prepared).val.mem r offset = s.mem r offset := by
  simp only [finish]
  exact DenseRoundtrip.dense_frame rows out _ _ r offset outside

def writtenCell {α : Type} [Inhabited α] (M : Algebra α) (x : α) : Cell α :=
  Cell.mk .real (M.cast (some .fp32) .real .real x)

private theorem finish_value {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (regs : Registers) (out : RegionName) (s : State α)
    (values : Values α .real [rows])
    (laneValues : s.regs .nat [rows] regs.lane = some (fun i => i.1.val))
    (prepared : s.regs .real [rows] regs.value = some values) (i : Fin rows) :
    (finish M rows regs out s values laneValues prepared).val.mem out i.val =
      writtenCell M (values (i,PUnit.unit)) := by
  simp only [finish]
  rw [PointwiseScratch.dense_at rows out _ _ _ i.isLt]
  rfl

private theorem axisFrame {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat)
    (regs : Registers) (s : State α) :
    (axisPrepare M rows regs s).val.mem = s.mem := rfl

private theorem loaded_frame {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat)
    (regs : Registers) (s : State α) (left right : RegionName) (leftIndex rightIndex : Offset) :
    (loadedState M rows regs s left right leftIndex rightIndex).mem = s.mem := rfl

attribute [local irreducible] axisPrepare loadedState finish in
theorem execution {α : Type} [Inhabited α] (M : Algebra α)
    (limits : RegionName → Nat) (rows : Nat) (regs : Registers) (left right out : RegionName)
    (leftIndex rightIndex : Offset) (s : State α)
    (leftBound : ∀ i : Fin rows, leftIndex.evaluate i.val < limits left)
    (rightBound : ∀ i : Fin rows, rightIndex.evaluate i.val < limits right)
    (outBound : rows ≤ limits out) :
    ∃ t, Trace M limits (sourceBody rows regs left right out leftIndex rightIndex) s t ∧
      (∀ r offset, r ≠ out ∨ rows ≤ offset → t.mem r offset = s.mem r offset) ∧
      ∀ i : Fin rows, t.mem out i.val = writtenCell M
        (M.binary (some .fp32) .real .add
          ((s.mem left (leftIndex.evaluate i.val)).read .real)
          ((s.mem right (rightIndex.evaluate i.val)).read .real)) := by
  let ready := (axisPrepare M rows regs s).val
  let loaded := loadedState M rows regs ready left right leftIndex rightIndex
  let values := pairValues M rows ready left right leftIndex rightIndex
  have readyUnchanged : ready.mem = s.mem := axisFrame M rows regs s
  have loadedUnchanged : loaded.mem = ready.mem := loaded_frame M rows regs ready left right leftIndex rightIndex
  have laneReady := axisReady M rows regs s
  have loadedLane : loaded.regs .nat [rows] regs.lane = some (fun i => i.1.val) := by
    unfold loaded loadedState
    simpa only [State.setReg, if_neg regs.distinct] using laneReady
  have loadedValues : loaded.regs .real [rows] regs.value = some values := by
    unfold loaded loadedState
    simp [State.setReg, values]
  let result := finish M rows regs out loaded values loadedLane loadedValues
  have first : Trace M limits (axisCode rows regs) s ready :=
    ⟨(axisPrepare M rows regs s).property, axisSafe M rows regs s limits⟩
  have middle : Trace M limits (loadCode rows regs left right leftIndex rightIndex) ready loaded :=
    loaded_trace M rows regs ready left right leftIndex rightIndex laneReady limits leftBound rightBound
  have last : Trace M limits (finishCode rows regs out) loaded result.val :=
    ⟨result.property, finish_safe M rows regs out loaded values loadedLane loadedValues limits outBound⟩
  refine ⟨result.val, first.concat (middle.concat last), ?_, ?_⟩
  · intro r offset outside
    have frame := finish_frame M rows regs out loaded values loadedLane loadedValues r offset outside
    exact frame.trans (congrArg (fun mem : RegionName → Nat → Cell α => mem r offset)
      (loadedUnchanged.trans readyUnchanged))
  · intro i
    have stored := finish_value M rows regs out loaded values loadedLane loadedValues i
    have reads : values (i,PUnit.unit) = M.binary (some .fp32) .real .add
        ((s.mem left (leftIndex.evaluate i.val)).read .real)
        ((s.mem right (rightIndex.evaluate i.val)).read .real) := by
      dsimp only [values,pairValues]
      rw [readyUnchanged]
    exact stored.trans (congrArg (writtenCell M) reads)

#axiomsClean execution
end
end VeriTile.Triton.FP.FA4NativeNorm.FP32AddressAdd
