import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Original
import VeriTile.Triton.Float.StructuralSafetyLoops

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1400

def blockBody (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  match ((Kernels.candidate rows cols steps q).surfaceBody[2]? : Option ComputeStmt) with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def activeBlock (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  match blockBody rows cols steps q with
  | [.ifThenElse _ active _] => active
  | _ => []

def rowBody (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  match ((activeBlock rows cols steps q)[1]? : Option ComputeStmt) with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def columnIndices (cols : Nat) : Values Carrier .nat [cols] := fun i => i.1.val

def accumRow (M : Algebra Carrier) (cols cur : Nat)
    (mem : RegionName → Nat → Cell Carrier) (a : Values Carrier .real [cols]) :
    Values Carrier .real [cols] :=
  fun i => M.binary (some .fp32) .real .add (a i)
    ((mem "input0" (cur * cols + i.1.val)).read .real)

def rowState (M : Algebra Carrier) (cols cur : Nat) (s : State Carrier)
    (a : Values Carrier .real [cols]) : State Carrier :=
  (s.setReg "r0_row" .nat [] (fun _ => cur)).setReg "r0_colsum" .real [cols]
    (accumRow M cols cur s.mem a)

theorem row_run (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (within : cur < rows) (s : State Carrier) (a : Values Carrier .real [cols])
    (hc : s.regs .nat [cols] "r0_col" = some (columnIndices cols))
    (ha : s.regs .real [cols] "r0_colsum" = some a) :
    run M (rowBody rows cols steps q) (s.setReg "r0_row" .nat [] (fun _ => cur)) =
      some (rowState M cols cur s a) := by
  simp [rowBody, activeBlock, blockBody, Kernels.candidate, ComputeKernel.surfaceBody,
    rowState, accumRow, run, step, evalExpr, evalComputeOp, evalOp_unfold, numeric, bop,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    hc, ha, columnIndices, integralMod, Nat.mod_eq_of_lt within, Fin.isLt, Nat.mod_eq_of_lt]
  rfl

theorem row_safe (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (inside : cur < rows) (b : RegionName → Nat) (bound : Bounds rows cols b) (s : State Carrier)
    (hc : s.regs .nat [cols] "r0_col" = some (columnIndices cols))
    (a : Values Carrier .real [cols]) (ha : s.regs .real [cols] "r0_colsum" = some a) :
    Safety.traceSafeList M b (rowBody rows cols steps q) (s.setReg "r0_row" .nat [] (fun _ => cur)) := by
  simp [rowBody, activeBlock, blockBody, Kernels.candidate, ComputeKernel.surfaceBody,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold, numeric, bop, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    hc, ha, columnIndices, integralMod, Nat.mod_eq_of_lt inside, Fin.isLt, Nat.mod_eq_of_lt]
  intro i
  exact Nat.lt_of_lt_of_le (matrix_bound (⟨cur, inside⟩ : Fin rows) i) bound.input0

/-- The candidate's ascending stride-two row order for the witness grid. -/
def rowFold (M : Algebra Carrier) (rows cols cur : Nat) (mem : RegionName → Nat → Cell Carrier)
    (a : Values Carrier .real [cols]) : Values Carrier .real [cols] :=
  if cur < rows then rowFold M rows cols (cur + 2) mem (accumRow M cols cur mem a) else a
termination_by rows - cur
decreasing_by omega

def rowExecution (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (b : RegionName → Nat) (bound : Bounds rows cols b) (s : State Carrier)
    (a : Values Carrier .real [cols])
    (hc : s.regs .nat [cols] "r0_col" = some (columnIndices cols))
    (ha : s.regs .real [cols] "r0_colsum" = some a) :
    {t : State Carrier //
      range M "r0_row" cur rows 2 (rowBody rows cols steps q) s = some t ∧
      Safety.rangeSafe M b "r0_row" cur rows 2 (rowBody rows cols steps q) s ∧
      t.mem = s.mem ∧ t.regs .nat [cols] "r0_col" = some (columnIndices cols) ∧
      t.regs .real [cols] "r0_colsum" = some (rowFold M rows cols cur s.mem a)} := by
  by_cases inside : cur < rows
  · let next := rowState M cols cur s a
    have runNext := row_run M rows cols steps cur q inside s a hc ha
    have safeNext := row_safe M rows cols steps cur q inside b bound s hc a ha
    have colNext : next.regs .nat [cols] "r0_col" = some (columnIndices cols) := by
      simp [next, rowState, State.setReg_ne_name, hc]
    have valNext : next.regs .real [cols] "r0_colsum" = some (accumRow M cols cur s.mem a) := by
      simp [next, rowState]
    have memNext : next.mem = s.mem := rfl
    let finish := rowExecution M rows cols steps (cur + 2) q b bound next
      (accumRow M cols cur s.mem a) colNext valNext
    refine ⟨finish.val, ?_, ?_, finish.property.2.2.1.trans memNext, finish.property.2.2.2.1, ?_⟩
    · rw [range.eq_1]
      simp only [show (2 : Nat) ≠ 0 by decide, inside, ↓reduceIte, runNext, Option.bind_some]
      exact finish.property.1
    · rw [Safety.rangeSafe.eq_1]
      simp only [show (2 : Nat) ≠ 0 by decide, inside, ↓reduceIte, runNext]
      exact ⟨safeNext, finish.property.2.1⟩
    · have nextFold : rowFold M rows cols cur s.mem a =
          rowFold M rows cols (cur+2) next.mem (accumRow M cols cur s.mem a) := by
        rw [rowFold.eq_1, if_pos inside]
        rfl
      exact finish.property.2.2.2.2.trans (congrArg some nextFold.symm)
  · refine ⟨s, ?_, ?_, rfl, hc, ?_⟩
    · rw [range.eq_1]
      simp [inside]
    · rw [Safety.rangeSafe.eq_1]
      simp [inside]
    · rw [rowFold.eq_1]
      simpa only [inside, ↓reduceIte] using ha
termination_by rows - cur
decreasing_by omega

#axiomsClean row_run
#axiomsClean row_safe
#axiomsClean rowExecution
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
