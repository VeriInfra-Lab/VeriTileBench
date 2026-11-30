import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.AttentionWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceMaskScan

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (indexed_loop)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let vne_ptr : RegionName := "vne"
  let vcumsum_1_ptr : RegionName := "vcumsum_1"
  triton {
    r36_z = tl.arange($(rows))
    r36_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(rows)])
    for r36_lane in range($(128)) {
      r36_value = tl.where(r36_lane <= r36_z, (r36_value + tl.where(tl.load($(vne_ptr) + (r36_lane % $(128)), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))), r36_value)
    }
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(vcumsum_1_ptr) + r36_z, r36_value)
  }

theorem source (shifted : Bool) :
    (code 128).surfaceBody = ((SourceLayout.referenceBody shifted).drop 173).take 5 := by
  cases shifted <;> rfl

private def start (rows : Nat) : List ComputeStmt := (code rows).surfaceBody.take 2
private def loop (rows : Nat) : List ComputeStmt :=
  match ((code rows).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | none => []
  | some _ => []
private def finish (rows : Nat) : List ComputeStmt := (code rows).surfaceBody.drop 3

private theorem split_body (rows : Nat) :
    (code rows).surfaceBody =
      start rows ++ ([.forRangeDyn "r36_lane" (.constNat 0) (.constNat 128) (.constNat 1) (loop rows)] ++ finish rows) :=
  rfl

private structure Ready (rows : Nat) (s : State Word) : Prop where
  index : s.regs .nat [rows] "r36_z" = some (fun j => j.1.val)
  payload : ∃ value : Values Word .int [rows], s.regs .int [rows] "r36_value" = some value

private def initial (M : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run M (start rows) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [start, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
  try rfl

private theorem initial_ready (M : Algebra Word) (rows : Nat) (s : State Word) :
    Ready rows (initial M rows s).val := by
  constructor
  · simp [initial, State.setReg]
  · refine ⟨fun _ => 0, ?_⟩
    simp [initial, State.setReg]

private theorem initial_safe (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat) :
    Safety.traceSafeList M b (start rows) s := by
  simp [start, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]

private def iterate (M : Algebra Word) (rows cur : Nat) (s : State Word) (xs : Values Word .int [rows])
    (index : s.regs .nat [rows] "r36_z" = some (fun j => j.1.val))
    (payload : s.regs .int [rows] "r36_value" = some xs) :
    {t : State Word // run M (loop rows) (s.setReg "r36_lane" .nat [] (fun _ => cur)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [loop, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs,
    integralMod, index, payload]
  try rfl

private theorem iterate_safe (M : Algebra Word) (rows cur : Nat) (s : State Word) (b : RegionName → Nat)
    (ready : Ready rows s) (read : 128 ≤ b "vne") :
    Safety.traceSafeList M b (loop rows) (s.setReg "r36_lane" .nat [] (fun _ => cur)) := by
  obtain ⟨index, ⟨xs, payload⟩⟩ := ready
  simp [loop, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs,
    integralMod, index, payload, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  exact (Nat.mod_lt _ (by decide : 0 < 128)).trans_le read

private def storeResult (M : Algebra Word) (rows : Nat) (s : State Word) (xs : Values Word .int [rows])
    (index : s.regs .nat [rows] "r36_z" = some (fun j => j.1.val))
    (payload : s.regs .int [rows] "r36_value" = some xs) :
    {t : State Word // run M (finish rows) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [finish, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs,
    integralMod, index, payload]
  try rfl

private theorem store_safe (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (ready : Ready rows s) (write : rows ≤ b "vcumsum_1") :
    Safety.traceSafeList M b (finish rows) s := by
  obtain ⟨index, ⟨xs, payload⟩⟩ := ready
  simp [finish, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs,
    integralMod, index, payload, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  intro i
  exact i.isLt.trans_le write

/-- The subsequent diagonal check compares one scan cell to itself. Execution
therefore tracks register readiness and buffer bounds through this scan. -/
theorem execute (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read : 128 ≤ b "vne") (write : rows ≤ b "vcumsum_1") :
    ∃ t, Trace M b (code rows).surfaceBody s t := by
  let a := initial M rows s
  have begin : Trace M b (start rows) s a.val := ⟨a.property, initial_safe M rows s b⟩
  have advance (cur : Nat) (current : State Word) (_ : cur < 128) (ready : Ready rows current) :
      ∃ next, Trace M b (loop rows) (current.setReg "r36_lane" .nat [] (fun _ => cur)) next ∧
        Ready rows next := by
    obtain ⟨index, ⟨xs, payload⟩⟩ := ready
    let next := iterate M rows cur current xs index payload
    refine ⟨next.val, ⟨next.property, iterate_safe M rows cur current b ⟨index, ⟨xs, payload⟩⟩ read⟩, ?_⟩
    constructor
    · simp [next, iterate, State.setReg, index]
    · simp [next, iterate, State.setReg]
  obtain ⟨mid, scanned, ready⟩ := indexed_loop M b "r36_lane" 128 (loop rows)
    (fun _ => Ready rows) a.val (initial_ready M rows s) advance
  obtain ⟨index, ⟨xs, payload⟩⟩ := ready
  let result := storeResult M rows mid xs index payload
  have last : Trace M b (finish rows) mid result.val :=
    ⟨result.property, store_safe M rows mid b ⟨index, ⟨xs, payload⟩⟩ write⟩
  rw [split_body]
  exact ⟨result.val, begin.concat (scanned.concat last)⟩

#axiomsClean source
#axiomsClean split_body
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceMaskScan
