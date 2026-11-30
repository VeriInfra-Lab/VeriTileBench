import bench.bug_detection.tasks.ben_softmax_logdomain.Proofs.FP.Source
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows
import bench.support.FP.SiluExpansion

namespace VeriTile.Triton.FP.LogSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1800

def execution (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier) (positive : 0 < width) :
    {t : State Carrier // run M (source candidate rows width).surfaceBody s = some t} := by
  cases candidate
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [source, originalSource, candidateSource, ComputeKernel.surfaceBody, run, step, evalExpr,
      evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, TileShape.axisDim, positive]
    rfl

def offset {rows width : Nat} (i : TileIndex [rows,width]) : Nat :=
  i.1.val * width + i.2.1.val

theorem matrix_bound {rows width : Nat} (r : Fin rows) (j : Fin width) :
    r.val * width + j.val < rows*width := by
  have h : r.val * width + j.val < (r.val+1)*width := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left j.isLt _
  exact h.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt r.isLt))

def widen (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .real [rows,width] :=
  fun i => M.cast (some .fp32) .bf16 .real ((s.mem "x" (offset i)).read .bf16)

def maxima (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .real [rows,1] :=
  M.reduceMax (some .fp32) (shape:=[rows,width]) 1 Bool.true (widen M rows width s)

def center (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .real [rows,width] :=
  fun i => M.binary (some .fp32) .real .sub (widen M rows width s i)
    (maxima M rows width s (i.1,(0 : Fin 1),PUnit.unit))

def exponent (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .real [rows,width] :=
  fun i => M.unary (some .fp32) .exp (center M rows width s i)

def totals (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .real [rows,1] :=
  M.reduceSum (some .fp32) (shape:=[rows,width]) 1 Bool.true (exponent M rows width s)

def output32 (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier) :
    Values Carrier .real [rows,width] :=
  fun i =>
    let total := totals M rows width s (i.1,(0 : Fin 1),PUnit.unit)
    if candidate then M.unary (some .fp32) .exp
      (M.binary (some .fp32) .real .sub (center M rows width s i)
        (M.unary (some .fp32) .log total))
    else M.binary (some .fp32) .real .div (exponent M rows width s i) total

def result (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,width] :=
  fun i => M.cast none .real .bf16 (output32 M candidate rows width s i)

theorem execution_mem (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier) (positive : 0 < width) :
    (execution M candidate rows width s positive).val.mem =
      ((TileShape.allIndices [rows,width]).foldl
        (fun t i => t.write "out" (offset i) (Cell.mk .bf16 (result M candidate rows width s i))) s).mem := by
  cases candidate <;> simp only [execution]
  all_goals rw [FP.SiluExpansion.scatter_memory, FP.SiluExpansion.scatter_memory]
  all_goals simp only [offset, result, output32, totals, exponent, center, maxima, widen, bop, ofFloat, toFloat,
    Broadcast.leftIndex, Broadcast.rightIndex, Function.comp_apply,
    Bool.false_eq_true, ↓reduceIte, id_eq]
  all_goals rfl

theorem output_cell (M : Algebra Carrier) (candidate : Bool) (rows width : Nat)
    (s : State Carrier) (positive : 0 < width) (i : TileIndex [rows,width]) :
    (execution M candidate rows width s positive).val.mem "out" (offset i) =
      Cell.mk .bf16 (result M candidate rows width s i) := by
  rw [execution_mem]
  apply State.scatter_readback
  have equal : @offset rows width = TileShape.linearIndex [rows,width] := by
    funext j
    simp [offset, TileShape.linearIndex, TileShape.product]
  rw [equal]
  exact FP.DenseTile.linearIndex_injective [rows,width]

theorem output_zero (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier)
    (rowPositive : 0 < rows) (widthPositive : 0 < width) :
    (execution M candidate rows width s widthPositive).val.mem "out" 0 =
      Cell.mk .bf16 (result M candidate rows width s
        (⟨0,rowPositive⟩,⟨0,widthPositive⟩,PUnit.unit)) := by
  simpa only [offset, Nat.zero_mul, Nat.zero_add] using
    output_cell M candidate rows width s widthPositive (⟨0,rowPositive⟩,⟨0,widthPositive⟩,PUnit.unit)

theorem safe (M : Algebra Carrier) (candidate : Bool) (rows width : Nat)
    (b : RegionName → Nat) (x : rows*width ≤ b "x")
    (y : rows*width ≤ b "out") (s : State Carrier) (positive : 0 < width) :
    Safety.traceSafeList M b (source candidate rows width).surfaceBody s := by
  cases candidate <;> simp [source, originalSource, candidateSource, ComputeKernel.surfaceBody,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive, run, step,
    evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    State.scatter_regs, TileShape.dropInsertedIndex, TileShape.axisDim, positive]
  all_goals simp only [Safety.safeOp.eq_def, true_and, and_true]
  all_goals exact ⟨fun i j => Nat.lt_of_lt_of_le (matrix_bound i j) x,
    fun i j => Nat.lt_of_lt_of_le (matrix_bound i j) y⟩

#axiomsClean execution
#axiomsClean execution_mem
#axiomsClean output_cell
#axiomsClean output_zero
#axiomsClean safe
end
end VeriTile.Triton.FP.LogSoftmax
