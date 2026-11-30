import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CutLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ValueCutSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open Positions (position width inverse)
open RankLoop (caps)
open CutLoop (Ready chosen counted chosen_rank counted_next)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices TileShape.discreteBoolSum

private abbrev regs := CutLoop.valueRegisters

private def code : ComputeKernel :=
  let buffer := RankLoop.dataBuffer
  triton {
    r18_z = tl.arange($(128))
    r18_lane = tl.arange($(128))
    r18_row_values = tl.load($(buffer) + r18_lane[None, :], dtype=tl.int64)
    r18_rank = tl.full([$(128), $(128)], $(0), dtype=tl.int64)
    for r18_other in range($(128)) {
      r18_rank = r18_rank + tl.where(((tl.load($(buffer) + (r18_other % $(128)), dtype=tl.int64) < r18_row_values) | ((tl.load($(buffer) + (r18_other % $(128)), dtype=tl.int64) == r18_row_values) & (r18_other < r18_lane[None, :]))), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r18_selected = r18_rank == tl.cast(r18_z[:, None], tl.int64)
    r18_value = tl.full([$(128)], $(0), dtype=tl.int64)
    for r18_cutoff in range($(128)) {
      r18_value = r18_value + tl.cast(tl.sum(r18_selected & (r18_lane[None, :] > r18_cutoff), axis=1), tl.int64)
    }
  }

private abbrev body := code.surfaceBody.drop 5
private abbrev beginCode := body.take 2

private def loopCode : List ComputeStmt :=
  match (body.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ content) => content
  | _ => []

private theorem loop_layout :
    body = beginCode ++
      [.forRangeDyn regs.cutoff (.constNat 0) (.constNat width) (.constNat 1) loopCode] := rfl

private theorem source :
    body = (Kernels.candidate.surfaceBody.drop 93).take 3 := rfl

private def prepare (M : Algebra Word) (s : State Word) (ready : RankLoop.Ready regs.toRegisters s width) :
    {t : State Word // run M beginCode s = some t} := by
  have ranks := RankLoop.rank_buffer regs.toRegisters s ready
  have rows := ready.rows
  dsimp [regs, CutLoop.valueRegisters, RankLoop.valueRegisters] at ranks rows
  refine ⟨?_, ?_⟩
  swap
  simp [code, body, beginCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, bop, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, ranks, rows, ofFloat, toFloat]
  try rfl

private theorem initialized (M : Algebra Word) (s : State Word) (ready : RankLoop.Ready regs.toRegisters s width) :
    Ready regs (prepare M s ready).val 0 := by
  have lanes := ready.lanes
  have rows := ready.rows
  dsimp [regs, CutLoop.valueRegisters, RankLoop.valueRegisters] at lanes rows
  refine ⟨ready.input, ?_, ?_, ?_, ?_⟩
  · simp [prepare, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, State.setReg, rows]
  · simp [prepare, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, State.setReg, lanes]
  · simp [prepare, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, State.setReg]
    exact funext chosen_rank
  · simp [prepare, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, State.setReg, counted]
    funext i
    rfl

private theorem initial_safe (M : Algebra Word) (s : State Word) :
    Safety.traceSafeList M caps beginCode s := by
  simp [code, body, beginCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, bop, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, ofFloat, toFloat, Safety.traceSafeList,
    Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]
  repeat' split <;> simp_all [Safety.traceSafeList]

private def update (M : Algebra Word) (cur : Nat) (s : State Word) (ready : Ready regs s cur) :
    {t : State Word // run M loopCode (s.setReg regs.cutoff .nat [] (fun _ => cur)) = some t} := by
  have selected := ready.selected
  have values := ready.count
  have lanes := ready.lanes
  dsimp [regs, CutLoop.valueRegisters, RankLoop.valueRegisters] at selected values lanes
  refine ⟨?_, ?_⟩
  swap
  simp [code, body, loopCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, State.scatter_regs,
    integralMod, ofFloat, toFloat, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, selected, values, lanes]
  try rfl

private theorem update_ready (M : Algebra Word) (cur : Nat) (s : State Word) (ready : Ready regs s cur) :
    Ready regs (update M cur s ready).val (cur + 1) := by
  have selected := ready.selected
  have values := ready.count
  have lanes := ready.lanes
  have rows := ready.rows
  dsimp [regs, CutLoop.valueRegisters, RankLoop.valueRegisters] at selected values lanes rows
  refine ⟨ready.input, ?_, ?_, ?_, ?_⟩
  · simp [update, State.setReg, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, rows]
  · simp [update, State.setReg, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, lanes]
  · simp [update, State.setReg, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, selected]
  · simp [update, State.setReg, regs, CutLoop.valueRegisters, RankLoop.valueRegisters]
    funext i
    simpa only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex] using counted_next cur i

private theorem update_safe (M : Algebra Word) (cur : Nat) (s : State Word) (ready : Ready regs s cur) :
    Safety.traceSafeList M caps loopCode (s.setReg regs.cutoff .nat [] (fun _ => cur)) := by
  have selected := ready.selected
  have values := ready.count
  have lanes := ready.lanes
  dsimp [regs, CutLoop.valueRegisters, RankLoop.valueRegisters] at selected values lanes
  simp [code, body, loopCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, State.scatter_regs,
    integralMod, ofFloat, toFloat, regs, CutLoop.valueRegisters, RankLoop.valueRegisters, selected, values, lanes,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def]

attribute [local irreducible] prepare update Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word) (ranked : RankLoop.Ready regs.toRegisters s width) :
    ∃ t, Trace M caps ((Kernels.candidate.surfaceBody.drop 93).take 3) s t ∧ Ready regs t width := by
  let a := prepare M s ranked
  have before : Trace M caps beginCode s a.val := ⟨a.property, initial_safe M s⟩
  have advance (cur : Nat) (u : State Word) (_ : cur < width) (h : Ready regs u cur) :
      ∃ t, Trace M caps loopCode (u.setReg regs.cutoff .nat [] (fun _ => cur)) t ∧ Ready regs t (cur + 1) :=
    ⟨(update M cur u h).val, ⟨(update M cur u h).property, update_safe M cur u h⟩,
      update_ready M cur u h⟩
  obtain ⟨t, runCut, safeCut, ready⟩ := CutLoop.execute M regs loopCode advance 0 (by decide) a.val
    (initialized M s ranked)
  exact ⟨t, pin (pin (before.concat (Trace.rangeStmt runCut safeCut)) loop_layout.symm) source, ready⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ValueCutSource
