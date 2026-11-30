import bench.bug_detection.tasks.ben_row_parallel_tp2.Proofs.FP.Stages
import VeriTile.Triton.Float.StructuralSafetyLoops

namespace VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph

open VeriTile Triton FP.Structural

noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem rowMajor {rows cols : Nat} (r : Fin rows) (c : Fin cols) :
    r.val * cols + c.val < rows * cols := by
  calc
    r.val * cols + c.val < r.val * cols + cols := Nat.add_lt_add_left c.isLt _
    _ = (r.val + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ rows * cols := Nat.mul_le_mul_right _ r.isLt

private theorem shardMajor {rows half : Nat} (r : Fin rows) (c : Fin half)
    (shard : Nat) (small : shard < 2) :
    r.val * (2 * half) + (c.val + shard * half) < rows * (2 * half) := by
  have lane : c.val + shard * half < 2 * half := by
    have inside := c.isLt
    interval_cases shard <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] <;> omega
  exact rowMajor r ⟨c.val + shard * half, lane⟩

theorem original_safe_width (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (rows cols width : Nat)
    (hx : rows * width ≤ bounds "x") (hw : cols * width ≤ bounds "weight")
    (ho : rows * cols ≤ bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (Generic.originalSource rows cols width).surfaceBody initial := by
  simp [Generic.originalSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, step, run, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLt, natLe, numericEq, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs,
    VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.dot_supported]
  repeat' constructor
  all_goals
    intro i j
    first
    | exact (rowMajor i j).trans_le hx
    | exact (rowMajor j i).trans_le hw
    | exact (rowMajor i j).trans_le hw
    | exact (rowMajor i j).trans_le ho

private theorem setup_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (rows cols half : Nat) (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (Generic.setupSource rows cols half).surfaceBody s := by
  simp [Generic.setupSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeOp.eq_def, step, run, evalExpr, evalOp_unfold, State.setReg, Option.bind]

private theorem shard_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (rows cols half shard : Nat) (within : shard < 2)
    (hx : rows * (2 * half) ≤ bounds "x") (hw : cols * (2 * half) ≤ bounds "weight")
    (hp : rows * cols ≤ bounds "partial") (ho : rows * cols ≤ bounds "out") (s : State Carrier)
    (hr : s.regs .nat [rows] "r" = some (fun i => i.1.val))
    (hk : s.regs .nat [half] "k" = some (fun i => i.1.val))
    (hj : s.regs .nat [cols] "j" = some (fun i => i.1.val)) :
    Safety.traceSafeList (model rest) bounds (Generic.body rows cols half)
      (s.setReg "shard" .nat [] (fun _ => shard)) := by
  interval_cases shard <;>
    simp [Generic.body, Generic.candidateSource, ComputeKernel.surfaceBody,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
      Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive, step, run, evalExpr, evalComputeOp, evalOp_unfold, State.setReg,
      numeric, natLt, natLe, numericEq, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, hr, hk, hj,
      VeriTile.Bench.BugDetection.ben_bias_addmm.SourceGraph.dot_supported]
  all_goals repeat' constructor
  all_goals
    intro i j
    first
    | simpa only [Nat.zero_mul, Nat.add_zero] using (shardMajor i j 0 (by decide)).trans_le hx
    | simpa only [Nat.zero_mul, Nat.add_zero] using (shardMajor j i 0 (by decide)).trans_le hw
    | simpa only [Nat.zero_mul, Nat.add_zero] using (shardMajor i j 0 (by decide)).trans_le hw
    | simpa only [Nat.one_mul] using (shardMajor i j 1 (by decide)).trans_le hx
    | simpa only [Nat.one_mul] using (shardMajor j i 1 (by decide)).trans_le hw
    | simpa only [Nat.one_mul] using (shardMajor i j 1 (by decide)).trans_le hw
    | exact (rowMajor i j).trans_le hp
    | exact (rowMajor i j).trans_le ho

theorem candidate_safe_width (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (rows cols half : Nat)
    (hx : rows * (2 * half) ≤ bounds "x") (hw : cols * (2 * half) ≤ bounds "weight")
    (hp : rows * cols ≤ bounds "partial") (ho : rows * cols ≤ bounds "out") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (Generic.candidateSource rows cols half).surfaceBody s := by
  let start := Generic.setupExecution rest rows cols half s
  have hr : start.val.regs .nat [rows] "r" = some (fun i => i.1.val) := by
    simp [start, Generic.setupExecution, State.setReg]
  have hk : start.val.regs .nat [half] "k" = some (fun i => i.1.val) := by
    simp [start, Generic.setupExecution, State.setReg]
  have hj : start.val.regs .nat [cols] "j" = some (fun i => i.1.val) := by
    simp [start, Generic.setupExecution, State.setReg]
  let first := Generic.body0Execution rest rows cols half start.val hr hk hj
  have hr' : first.val.regs .nat [rows] "r" = some (fun i => i.1.val) := by
    simp [first, Generic.body0Execution, State.scatter_regs, State.setReg, hr, hk, hj]
  have hk' : first.val.regs .nat [half] "k" = some (fun i => i.1.val) := by
    simp [first, Generic.body0Execution, State.scatter_regs, State.setReg, hr, hk, hj]
  have hj' : first.val.regs .nat [cols] "j" = some (fun i => i.1.val) := by
    simp [first, Generic.body0Execution, State.scatter_regs, State.setReg, hr, hk, hj]
  let second := Generic.body1Execution rest rows cols half first.val hr' hk' hj'
  have safe0 := shard_safe rest bounds rows cols half 0 (by decide) hx hw hp ho start.val hr hk hj
  have safe1 := shard_safe rest bounds rows cols half 1 (by decide) hx hw hp ho first.val hr' hk' hj'
  have loopRun := Generic.range_two rest (Generic.body rows cols half) start.val first.val
    second.val first.property second.property
  have safeLoop : Safety.rangeSafe (model rest) bounds "shard" 0 2 1
      (Generic.body rows cols half) start.val := by
    rw [Safety.rangeSafe.eq_1]
    simp only [Nat.one_ne_zero, if_false, show 0 < 2 by decide, if_true, first.property, Nat.zero_add]
    refine ⟨safe0, ?_⟩
    rw [Safety.rangeSafe.eq_1]
    simp only [Nat.one_ne_zero, if_false, show 1 < 2 by decide, if_true, second.property,
      show (1 : Nat) + 1 = 2 by decide]
    refine ⟨safe1, ?_⟩
    rw [Safety.rangeSafe.eq_1]
    simp
  rw [Generic.candidate_code, Safety.traceSafeList_append]
  refine ⟨setup_safe rest bounds rows cols half s, ?_⟩
  intro state executed
  have exactStart : state = start.val := Option.some.inj (executed.symm.trans start.property)
  subst state
  change Safety.traceSafeList (model rest) bounds
    [.forRangeDyn "shard" (.constNat 0) (.constNat 2) (.constNat 1) (Generic.body rows cols half)] start.val
  simpa [Safety.traceSafeList, Safety.stepSafe, Safety.safeOp.eq_def, step, run, evalOp_unfold, loopRun]
    using safeLoop

theorem original_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 32768 ≤ bounds "x") (hw : 4194304 ≤ bounds "weight")
    (_hp : 32768 ≤ bounds "partial") (ho : 32768 ≤ bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalSource 16 2048).surfaceBody initial :=
  original_safe_width rest bounds 16 2048 2048 hx hw ho initial

theorem candidate_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 32768 ≤ bounds "x") (hw : 4194304 ≤ bounds "weight")
    (hp : 32768 ≤ bounds "partial") (ho : 32768 ≤ bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateSource 16 2048).surfaceBody initial :=
  candidate_safe_width rest bounds 16 2048 1024 hx hw hp ho initial

#axiomsClean original_safe
#axiomsClean candidate_safe

end
end VeriTile.Bench.BugDetection.ben_row_parallel_tp2.SourceGraph
