import bench.bug_detection.tasks.gemma_one_plus_w_bf16.Proofs.FP.Words
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Execution

namespace VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (offset widenedInput matrix_bound)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1800

def execution (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier) :
    {t : State Carrier // run M (source candidate rows width).surfaceBody s = some t} := by
  cases candidate
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [source, originalSource, candidateSource, ComputeKernel.surfaceBody, run, step, evalExpr,
      evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs]
    rfl

def gemmaScale (M : Algebra Carrier) (s : State Carrier) (j : Nat) : Carrier :=
  M.binary (some .fp32) .real .add (M.literal (some .fp32) .real 1.0)
    (M.fp32Load ((s.mem "weight" j).read .real))

def result (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,width] :=
  fun i =>
    let z := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.normalized M rows width 2048.0 s i
    let scale := gemmaScale M s i.2.1.val
    if candidate then M.binary none .bf16 .mul
      (M.cast none .real .bf16 z) (M.cast none .real .bf16 scale)
    else M.cast none .real .bf16 (M.binary (some .fp32) .real .mul z scale)

theorem execution_mem (M : Algebra Carrier) (candidate : Bool) (rows width : Nat) (s : State Carrier) :
    (execution M candidate rows width s).val.mem =
      ((TileShape.allIndices [rows,width]).foldl
        (fun t i => t.write "out" (offset i) (Cell.mk .bf16 (result M candidate rows width s i))) s).mem := by
  cases candidate <;> simp only [execution]
  all_goals rw [FP.SiluExpansion.scatter_memory, FP.SiluExpansion.scatter_memory]
  all_goals simp only [offset, result, gemmaScale, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.normalized,
    VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.sumSquares, widenedInput, bop, ofFloat, toFloat,
    Broadcast.leftIndex, Broadcast.rightIndex, Function.comp_apply,
    Bool.false_eq_true, ↓reduceIte, id_eq]
  all_goals rfl

theorem output_cell (M : Algebra Carrier) (candidate : Bool) (rows width : Nat)
    (s : State Carrier) (i : TileIndex [rows,width]) :
    (execution M candidate rows width s).val.mem "out" (offset i) =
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
    (execution M candidate rows width s).val.mem "out" 0 =
      Cell.mk .bf16 (result M candidate rows width s
        (⟨0,rowPositive⟩,⟨0,widthPositive⟩,PUnit.unit)) := by
  simpa only [offset, Nat.zero_mul, Nat.zero_add] using
    output_cell M candidate rows width s (⟨0,rowPositive⟩,⟨0,widthPositive⟩,PUnit.unit)

theorem safe (M : Algebra Carrier) (candidate : Bool) (rows width : Nat)
    (b : RegionName → Nat) (x : rows*width ≤ b "x") (w : width ≤ b "weight")
    (y : rows*width ≤ b "out") (s : State Carrier) :
    Safety.traceSafeList M b (source candidate rows width).surfaceBody s := by
  cases candidate <;> simp [source, originalSource, candidateSource, ComputeKernel.surfaceBody,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive, run, step,
    evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    State.scatter_regs, TileShape.dropInsertedIndex]
  all_goals simp only [Safety.safeOp.eq_def, true_and, and_true]
  all_goals exact ⟨fun i j => Nat.lt_of_lt_of_le (matrix_bound i j) x,
    fun j => Nat.lt_of_lt_of_le j.isLt w,
    fun i j => Nat.lt_of_lt_of_le (matrix_bound i j) y⟩

#axiomsClean execution
#axiomsClean execution_mem
#axiomsClean output_cell
#axiomsClean output_zero
#axiomsClean safe
end
end VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph
