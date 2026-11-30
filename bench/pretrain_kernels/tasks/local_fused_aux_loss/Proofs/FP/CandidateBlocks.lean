import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.CandidateRows

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1600

structure BlockReady (cols : Nat) (s : State Carrier) : Prop where
  grid : s.regs .nat [] "r0_grid" = some (fun _ => 2)
  indices : s.regs .nat [cols] "r0_col" = some (columnIndices cols)

def rowStart (M : Algebra Carrier) (cols block : Nat) (s : State Carrier) : State Carrier :=
  (s.setReg "r0_block" .nat [] (fun _ => block)).setReg "r0_colsum" .real [cols]
    (fun _ => M.literal (some .fp32) .real 0)

def partialScalar (M : Algebra Carrier) (cols : Nat) (q : ℝ)
    (s : State Carrier) (a : Values Carrier .real [cols]) : Carrier :=
  M.binary (some .fp32) .real .mul
    (M.reduceSum (some .fp32) (shape := [cols]) 0 Bool.false
      (fun j => M.binary (some .fp32) .real .mul (a j)
        ((s.mem "input1" j.1.val).read .real)) PUnit.unit)
    (M.literal (some .fp32) .real q)

def partialCell (M : Algebra Carrier) (rows cols block : Nat) (q : ℝ) (s : State Carrier) :
    Cell Carrier :=
  Cell.mk .real
    (if block < 2 then partialScalar M cols q s
      (rowFold M rows cols block s.mem (fun _ => M.literal (some .fp32) .real 0))
    else M.literal none .real 0)

def partialState (M : Algebra Carrier) (cols block : Nat) (q : ℝ)
    (s : State Carrier) (a : Values Carrier .real [cols]) : State Carrier :=
  (s.setReg "r0_partial" .real [] (fun _ => partialScalar M cols q s a)).write
    "candidate_vaux_forward_partials" block (Cell.mk .real (partialScalar M cols q s a))

def rowRemainder (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  (activeBlock rows cols steps q).drop 2

theorem remainder_run (M : Algebra Carrier) (rows cols steps block : Nat) (q : ℝ)
    (s : State Carrier) (a : Values Carrier .real [cols])
    (hc : s.regs .nat [cols] "r0_col" = some (columnIndices cols))
    (ha : s.regs .real [cols] "r0_colsum" = some a)
    (hb : s.regs .nat [] "r0_block" = some (fun _ => block)) :
    run M (rowRemainder rows cols steps q) s = some (partialState M cols block q s a) := by
  simp [rowRemainder, activeBlock, blockBody, Kernels.candidate, ComputeKernel.surfaceBody,
    partialState, partialScalar, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    numeric, bop, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, store, hc, ha, hb, columnIndices, integralMod, Fin.isLt, Nat.mod_eq_of_lt]
  rfl

theorem remainder_safe (M : Algebra Carrier) (rows cols steps block : Nat) (q : ℝ)
    (s : State Carrier) (a : Values Carrier .real [cols]) (b : RegionName → Nat)
    (bound : Bounds rows cols b) (inside : block < rows)
    (hc : s.regs .nat [cols] "r0_col" = some (columnIndices cols))
    (ha : s.regs .real [cols] "r0_colsum" = some a)
    (hb : s.regs .nat [] "r0_block" = some (fun _ => block)) :
    Safety.traceSafeList M b (rowRemainder rows cols steps q) s := by
  simp [rowRemainder, activeBlock, blockBody, Kernels.candidate, ComputeKernel.surfaceBody,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive, run, step,
    evalExpr, evalComputeOp, evalOp_unfold, numeric, bop, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, hc, ha, hb, columnIndices,
    integralMod, Fin.isLt, Nat.mod_eq_of_lt]
  simp only [Safety.safeOp.eq_def]
  simp [Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    Region.cast, evalOp_unfold, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    hc, columnIndices, integralMod, Fin.isLt, Nat.mod_eq_of_lt, hb, store, Option.bind, State.setReg_ne_name]
  exact ⟨fun i => Nat.lt_of_lt_of_le i.isLt bound.input1,
    Nat.lt_of_lt_of_le inside bound.partials⟩

theorem rowExecution_reg (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (b : RegionName → Nat) (bound : Bounds rows cols b) (s : State Carrier)
    (a : Values Carrier .real [cols])
    (hc : s.regs .nat [cols] "r0_col" = some (columnIndices cols))
    (ha : s.regs .real [cols] "r0_colsum" = some a)
    (d : TileDType) (sh : TileShape) (r : RegName)
    (hr : r ≠ "r0_row") (hs : r ≠ "r0_colsum") :
    (rowExecution M rows cols steps cur q b bound s a hc ha).val.regs d sh r =
      s.regs d sh r := by
  rw [rowExecution.eq_1]
  split
  · rw [rowExecution_reg _ _ _ _ _ _ _ _ _ _ _ _ d sh r hr hs]
    simp [rowState, State.setReg_ne_name, hr, hs]
  · rfl
termination_by rows - cur
decreasing_by omega

def blockCond : Op .bool [] :=
  .lt .nat .nil (.ref .nat [] "r0_block") (.ref .nat [] "r0_grid")

def inactiveBlock (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  match blockBody rows cols steps q with
  | [.ifThenElse _ _ inactive] => inactive
  | _ => []

theorem conditional_code (rows cols steps : Nat) (q : ℝ) :
    blockBody rows cols steps q =
      [.ifThenElse blockCond (activeBlock rows cols steps q) (inactiveBlock rows cols steps q)] := rfl

def initRowsCode (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  (activeBlock rows cols steps q).take 1

def runRowsCode (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  [.forRangeDyn "r0_row" (.ref .nat [] "r0_block") (.constNat rows) (.ref .nat [] "r0_grid")
    (rowBody rows cols steps q)]

theorem active_code (rows cols steps : Nat) (q : ℝ) :
    activeBlock rows cols steps q =
      initRowsCode rows cols steps q ++ runRowsCode rows cols steps q ++ rowRemainder rows cols steps q := rfl

theorem init_rows (M : Algebra Carrier) (rows cols steps block : Nat) (q : ℝ) (s : State Carrier) :
    run M (initRowsCode rows cols steps q) (s.setReg "r0_block" .nat [] (fun _ => block)) =
      some (rowStart M cols block s) := by
  simp [initRowsCode, activeBlock, blockBody, Kernels.candidate, ComputeKernel.surfaceBody, run, step,
    evalExpr, evalComputeOp, evalOp_unfold, rowStart, Option.bind, show (0.0 : ℝ) = 0 by norm_num]

theorem init_rows_safe (M : Algebra Carrier) (rows cols steps block : Nat) (q : ℝ)
    (b : RegionName → Nat) (s : State Carrier) :
    Safety.traceSafeList M b (initRowsCode rows cols steps q) (s.setReg "r0_block" .nat [] (fun _ => block)) := by
  simp [initRowsCode, activeBlock, blockBody, Kernels.candidate, ComputeKernel.surfaceBody,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    step, evalExpr, evalComputeOp, evalOp_unfold, Option.bind]
  simp only [Safety.safeOp.eq_def]

theorem launch_rows (M : Algebra Carrier) (rows cols steps block : Nat) (q : ℝ) (s : State Carrier)
    (ready : BlockReady cols s) :
    run M (runRowsCode rows cols steps q) (rowStart M cols block s) =
      (range M "r0_row" block rows 2 (rowBody rows cols steps q) (rowStart M cols block s)).bind some := by
  have grid : (rowStart M cols block s).regs .nat [] "r0_grid" = some (fun _ => 2) := by
    simp [rowStart, State.setReg_ne_name, ready.grid]
  have blockReg : (rowStart M cols block s).regs .nat [] "r0_block" = some (fun _ => block) := by
    simp [rowStart, State.setReg_ne_name]
  simp [runRowsCode, run, step, evalOp_unfold, Option.bind, grid, blockReg]

theorem launch_rows_safe (M : Algebra Carrier) (rows cols steps block : Nat) (q : ℝ)
    (b : RegionName → Nat) (s : State Carrier) (ready : BlockReady cols s)
    (innerSafe : Safety.rangeSafe M b "r0_row" block rows 2
      (rowBody rows cols steps q) (rowStart M cols block s)) :
    Safety.traceSafeList M b (runRowsCode rows cols steps q) (rowStart M cols block s) := by
  have grid : (rowStart M cols block s).regs .nat [] "r0_grid" = some (fun _ => 2) := by
    simp [rowStart, State.setReg_ne_name, ready.grid]
  have blockReg : (rowStart M cols block s).regs .nat [] "r0_block" = some (fun _ => block) := by
    simp [rowStart, State.setReg_ne_name]
  simp [runRowsCode, Safety.traceSafeList, Safety.stepSafe, Safety.safeOp, step,
    evalOp_unfold, Option.bind, grid, blockReg, innerSafe]
  split <;> trivial

def blockExecution (M : Algebra Carrier) (rows cols steps block : Nat) (q : ℝ)
    (b : RegionName → Nat) (bound : Bounds rows cols b) (inside : block < rows)
    (s : State Carrier) (ready : BlockReady cols s) :
    {t : State Carrier //
      run M (blockBody rows cols steps q) (s.setReg "r0_block" .nat [] (fun _ => block)) = some t ∧
      Safety.traceSafeList M b (blockBody rows cols steps q)
        (s.setReg "r0_block" .nat [] (fun _ => block)) ∧ BlockReady cols t ∧
      t.mem = (s.write "candidate_vaux_forward_partials" block (partialCell M rows cols block q s)).mem} := by
  by_cases active : block < 2
  · let init := rowStart M cols block s
    let accum := fun _ : TileIndex [cols] => M.literal (some .fp32) .real 0
    have hcol : init.regs .nat [cols] "r0_col" = some (columnIndices cols) := by
      simp [init, rowStart, State.setReg_ne_name, ready.indices]
    have hacc : init.regs .real [cols] "r0_colsum" = some accum := by
      simp [init, rowStart, accum]
    let inner := rowExecution M rows cols steps block q b bound init accum hcol hacc
    have regBlock : inner.val.regs .nat [] "r0_block" = some (fun _ => block) := by
      rw [rowExecution_reg M rows cols steps block q b bound init accum hcol hacc .nat [] _ (by decide) (by decide)]
      simp [init, rowStart, State.setReg_ne_name]
    have memEqual : inner.val.mem = s.mem := inner.property.2.2.1
    have regAcc : inner.val.regs .real [cols] "r0_colsum" =
        some (rowFold M rows cols block s.mem accum) := inner.property.2.2.2.2
    have tailRun := remainder_run M rows cols steps block q inner.val _ inner.property.2.2.2.1 regAcc regBlock
    have tailSafe := remainder_safe M rows cols steps block q inner.val _ b bound inside
      inner.property.2.2.2.1 regAcc regBlock
    let final := partialState M cols block q inner.val (rowFold M rows cols block s.mem accum)
    let entry := s.setReg "r0_block" .nat [] (fun _ => block)
    have ranInit : run M (initRowsCode rows cols steps q) entry = some init :=
      init_rows M rows cols steps block q s
    have ranRows : run M (runRowsCode rows cols steps q) init = some inner.val :=
      (launch_rows M rows cols steps block q s ready).trans
        (congrArg (fun o => o.bind some) inner.property.1)
    have ranActive : run M (activeBlock rows cols steps q) entry = some final := by
      rw [active_code, run_append, run_append, ranInit, Option.bind_some, ranRows, Option.bind_some]
      exact tailRun
    have safeActive : Safety.traceSafeList M b (activeBlock rows cols steps q) entry := by
      rw [active_code, Safety.traceSafeList_append, Safety.traceSafeList_append]
      refine ⟨⟨init_rows_safe M rows cols steps block q b s, ?_⟩, ?_⟩
      · intro t ran
        rw [ranInit] at ran
        cases Option.some.inj ran
        exact launch_rows_safe M rows cols steps block q b s ready inner.property.2.1
      · intro t ran
        rw [run_append, ranInit, Option.bind_some, ranRows] at ran
        cases Option.some.inj ran
        exact tailSafe
    refine ⟨final, ?_, ?_, ?_, ?_⟩
    · rw [conditional_code]
      simp [blockCond, run, step, evalOp_unfold, Option.bind, numeric, natLt, bop,
        Broadcast.leftIndex, Broadcast.rightIndex, State.setReg_ne_name, ready.grid, active]
      change (run M (activeBlock rows cols steps q) entry).bind some = some final
      exact congrArg (fun o => o.bind some) ranActive
    · rw [conditional_code]
      simp [blockCond, Safety.traceSafeList, Safety.stepSafe, Safety.safeOp, step,
        evalOp_unfold, Option.bind, numeric, natLt, bop, Broadcast.leftIndex, Broadcast.rightIndex,
        State.setReg_ne_name, ready.grid, active]
      exact ⟨safeActive, by split <;> trivial⟩
    · constructor
      · have hpartial : ("r0_grid" : RegName) ≠ "r0_partial" := by decide
        have hrow : ("r0_grid" : RegName) ≠ "r0_row" := by decide
        have hsum : ("r0_grid" : RegName) ≠ "r0_colsum" := by decide
        have hgrid : init.regs .nat [] "r0_grid" = some (fun _ => 2) := by
          simp [init, rowStart, State.setReg_ne_name, ready.grid]
        simpa only [final, partialState, State.write_regs, State.setReg_ne_name (h := hpartial)] using
          (rowExecution_reg M rows cols steps block q b bound init accum hcol hacc .nat []
            "r0_grid" hrow hsum).trans hgrid
      · simp [final, partialState, State.setReg_ne_name, inner.property.2.2.2.1]
    · simp [final, partialState, partialCell, active, accum, partialScalar, State.write, memEqual]
  · let final := (s.setReg "r0_block" .nat [] (fun _ => block)).write
      "candidate_vaux_forward_partials" block (Cell.mk .real (M.literal none .real 0))
    refine ⟨final, ?_, ?_, ?_, ?_⟩
    · simp [final, blockBody, Kernels.candidate, ComputeKernel.surfaceBody, run, step, evalExpr,
        evalOp_unfold, numeric, bop, natLt, Region.cast, Broadcast.leftIndex, Broadcast.rightIndex,
        Option.bind, ready.grid, active, State.setReg_ne_name, store, show (0.0 : ℝ) = 0 by norm_num]
    · simp [blockBody, Kernels.candidate, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
        Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
        Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
        numeric, bop, natLt, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
        Option.bind, ready.grid, active, State.setReg_ne_name, store]
      exact Nat.lt_of_lt_of_le inside bound.partials
    · exact ⟨by simp [final, State.setReg_ne_name, ready.grid],
        by simp [final, State.setReg_ne_name, ready.indices]⟩
    · simp [final, partialCell, active, State.write]

#axiomsClean remainder_run
#axiomsClean remainder_safe
#axiomsClean rowExecution_reg
#axiomsClean conditional_code
#axiomsClean active_code
#axiomsClean init_rows
#axiomsClean init_rows_safe
#axiomsClean launch_rows
#axiomsClean launch_rows_safe
#axiomsClean blockExecution
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
