import bench.bug_detection.tasks.rmsnorm_no_upcast.Proofs.FP.Model
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Execution

namespace VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (offset matrix_bound)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1300

def HasTypedSum (M : Algebra Carrier) : Prop :=
  ∀ (p : Option ComputeDType) {shape : TileShape} (ax : Fin shape.length) (keep : Bool)
    (a : Values Carrier .bf16 shape),
    M.reduceSumTyped p .bf16 ax keep a = some (bf16Sum ax keep a)

def execution (M : Algebra Carrier) (supported : HasTypedSum M)
    (rows width : Nat) (s : State Carrier) :
    {t : State Carrier // run M (candidateSource rows width).surfaceBody s = some t} := by
  unfold HasTypedSum at supported
  refine ⟨?_, ?_⟩
  swap
  simp [candidateSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, supported]
  rfl

def bfInput (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,width] :=
  fun i => M.cast none .bf16 .bf16 ((s.mem "x" (offset i)).read .bf16)

def squares (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,width] :=
  fun i => M.binary none .bf16 .mul (bfInput M rows width s i) (bfInput M rows width s i)

def rowSum (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :=
  bf16Sum (shape := [rows,width]) 1 Bool.true (squares M rows width s)

def variance (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,1] :=
  fun i =>
    let mean := M.binary none .real .div (M.cast (some .fp32) .bf16 .real (rowSum M rows width s i))
      (M.literal none .real 2048.0)
    let narrow := M.cast none .real .bf16 mean
    let eps := M.cast none .real .bf16 (M.literal none .real 0.000001)
    M.cast none .bf16 .bf16 (M.binary (some .fp32) .bf16 .add narrow eps)

def inverse (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,1] :=
  fun i => M.cast none .real .bf16 (M.unary (some .fp32) .rsqrt
    (M.cast (some .fp32) .bf16 .real (variance M rows width s i)))

def normalized (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,width] :=
  fun i => M.cast none .bf16 .bf16 (M.binary (some .fp32) .bf16 .mul (bfInput M rows width s i)
    (inverse M rows width s (i.1,(0 : Fin 1),PUnit.unit)))

def result (M : Algebra Carrier) (rows width : Nat) (s : State Carrier) :
    Values Carrier .bf16 [rows,width] :=
  fun i =>
    let w := M.cast none .real .bf16 (M.fp32Load ((s.mem "weight" i.2.1.val).read .real))
    M.cast none .bf16 .bf16 (M.binary none .bf16 .mul w (normalized M rows width s i))

theorem execution_mem (M : Algebra Carrier) (supported : HasTypedSum M)
    (rows width : Nat) (s : State Carrier) :
    (execution M supported rows width s).val.mem =
      ((TileShape.allIndices [rows,width]).foldl
        (fun t i => t.write "out" (offset i) (Cell.mk .bf16 (result M rows width s i))) s).mem := by
  simp only [execution]
  rw [FP.SiluExpansion.scatter_memory, FP.SiluExpansion.scatter_memory]
  simp only [offset, result, normalized, inverse, variance, rowSum, squares, bfInput,
    bop, ofFloat, toFloat, Broadcast.leftIndex, Broadcast.rightIndex, Function.comp_apply, id_eq]
  rfl

theorem output_cell (M : Algebra Carrier) (supported : HasTypedSum M) (rows width : Nat)
    (s : State Carrier) (i : TileIndex [rows,width]) :
    (execution M supported rows width s).val.mem "out" (offset i) = Cell.mk .bf16 (result M rows width s i) := by
  rw [execution_mem]
  apply State.scatter_readback
  have equal : @offset rows width = TileShape.linearIndex [rows,width] := by
    funext j
    simp [offset, TileShape.linearIndex, TileShape.product]
  rw [equal]
  exact FP.DenseTile.linearIndex_injective [rows,width]

theorem output_zero (M : Algebra Carrier) (supported : HasTypedSum M) (rows width : Nat)
    (s : State Carrier) (r : 0 < rows) (c : 0 < width) :
    (execution M supported rows width s).val.mem "out" 0 =
      Cell.mk .bf16 (result M rows width s (⟨0,r⟩,⟨0,c⟩,PUnit.unit)) := by
  simpa only [offset, Nat.zero_mul, Nat.zero_add] using
    output_cell M supported rows width s (⟨0,r⟩,⟨0,c⟩,PUnit.unit)

theorem safe (M : Algebra Carrier) (supported : HasTypedSum M) (rows width : Nat)
    (b : RegionName → Nat) (x : rows*width ≤ b "x") (w : width ≤ b "weight")
    (y : rows*width ≤ b "out") (s : State Carrier) :
    Safety.traceSafeList M b (candidateSource rows width).surfaceBody s := by
  unfold HasTypedSum at supported
  simp [candidateSource, ComputeKernel.surfaceBody,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive, run, step,
    evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    State.scatter_regs, TileShape.dropInsertedIndex, supported]
  simp only [Safety.safeOp.eq_def, true_and, and_true]
  exact ⟨fun i j => Nat.lt_of_lt_of_le (matrix_bound i j) x,
    fun j => Nat.lt_of_lt_of_le j.isLt w,
    fun i j => Nat.lt_of_lt_of_le (matrix_bound i j) y⟩

#axiomsClean execution
#axiomsClean execution_mem
#axiomsClean output_cell
#axiomsClean output_zero
#axiomsClean safe
end
end VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph
