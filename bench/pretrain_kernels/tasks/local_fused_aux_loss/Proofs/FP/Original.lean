import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1400

structure Bounds (rows cols : Nat) (b : RegionName → Nat) : Prop where
  input0 : rows * cols ≤ b "input0"
  input1 : cols ≤ b "input1"
  configuration : 1 ≤ b "configurationSmCount"
  sum1 : cols ≤ b "vsum_1"
  mul : cols ≤ b "vmul"
  sum2 : 1 ≤ b "vsum_2"
  scale : 1 ≤ b "vmul_1"
  partials : rows ≤ b "candidate_vaux_forward_partials"
  forward : 1 ≤ b "candidate_vaux_forward"
  out : 1 ≤ b "out"

theorem matrix_bound {rows cols : Nat} (row : Fin rows) (col : Fin cols) :
    row.val * cols + col.val < rows * cols := by
  have hr := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt row.isLt)
  rw [Nat.succ_mul] at hr
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _) hr

def originalExecution (M : Algebra Carrier) (rows cols : Nat) (q : ℝ) (s : State Carrier) :
    {t : State Carrier // run M (Kernels.original rows cols q).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [Kernels.original, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs]
  rfl

def originalColumn (M : Algebra Carrier) (rows cols : Nat) (s : State Carrier) :
    Values Carrier .real [cols] :=
  fun i => M.cast (some .fp32) .real .real
    (M.reduceSum (some .fp32) (shape := [cols, rows]) 1 Bool.false
      (fun j => Cell.read .real (s.mem "input0" (j.2.1.val * cols + j.1.val))) i)

def originalWeight (M : Algebra Carrier) (rows cols : Nat) (s : State Carrier) :
    Values Carrier .real [cols] :=
  fun i => M.cast (some .fp32) .real .real
    (M.binary (some .fp32) .real .mul (originalColumn M rows cols s i)
      (Cell.read .real (s.mem "input1" i.1.val)))

def originalScalar (M : Algebra Carrier) (rows cols : Nat) (q : ℝ) (s : State Carrier) : Carrier :=
  M.fp32Load (M.cast (some .fp32) .real .real
    (M.binary (some .fp32) .real .mul
      (M.cast (some .fp32) .real .real
        (M.reduceSum (some .fp32) (shape := [1, cols]) 1 Bool.false
          (fun j => originalWeight M rows cols s j.2) ((0 : Fin 1), PUnit.unit)))
      (M.literal (some .fp32) .real q)))

theorem original_cell (M : Algebra Carrier) (rows cols : Nat) (q : ℝ) (s : State Carrier) :
    (originalExecution M rows cols q s).val.mem "out" 0 = Cell.mk .real (originalScalar M rows cols q s) := by
  have indices : TileShape.allIndices [1] = [((0 : Fin 1), PUnit.unit)] := rfl
  simp only [originalExecution, indices, List.foldl_cons, List.foldl_nil, State.write_same, Cell.read_same, dense_read,
    originalScalar, originalWeight, originalColumn, ofFloat, toFloat, bop, id_eq,
    dense_frame cols "vsum_1" _ _ "input1" _ (Or.inl (by decide))]
  congr 8
  funext i
  rw [dense_read (i := i.2.1)]
  simp only [Cell.read_same]
  rw [dense_read (i := i.2.1)]
  simp only [Cell.read_same]
  rcases i with ⟨outer, col, ⟨⟩⟩
  rfl

theorem original_safe (M : Algebra Carrier) (rows cols : Nat) (q : ℝ) (s : State Carrier)
    (b : RegionName → Nat) (within : Bounds rows cols b) :
    Safety.traceSafeList M b (Kernels.original rows cols q).surfaceBody s := by
  simp [Kernels.original, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs]
  simp only [Safety.safeOp.eq_def]
  simp [Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    evalOp_unfold, numeric, bop, Region.cast, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact within.out
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) within.sum2
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) within.scale
    | intro i j; exact Nat.lt_of_lt_of_le (matrix_bound j i) within.input0
    | intro i; exact Nat.lt_of_lt_of_le i.2.1.isLt within.mul
    | intro i; first
      | exact Nat.lt_of_lt_of_le i.isLt within.sum1
      | exact Nat.lt_of_lt_of_le i.isLt within.input1
      | exact Nat.lt_of_lt_of_le i.isLt within.mul

#axiomsClean matrix_bound
#axiomsClean originalExecution
#axiomsClean original_cell
#axiomsClean original_safe
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
