import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RankLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.IndexRankSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open WitnessInput (positions)
open Positions (width position)
open RankLoop (Ready dataBuffer inputWords inputData rankWords counted counted_next caps)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev regs := RankLoop.indexRegisters

private def code : ComputeKernel :=
  let buffer := dataBuffer
  triton {
    r19_z = tl.arange($(128))
    r19_lane = tl.arange($(128))
    r19_row_values = tl.load($(buffer) + r19_lane[None, :], dtype=tl.int64)
    r19_rank = tl.full([$(128), $(128)], $(0), dtype=tl.int64)
    for r19_other in range($(128)) {
      r19_rank = r19_rank + tl.where(((tl.load($(buffer) + (r19_other % $(128)), dtype=tl.int64) < r19_row_values) | ((tl.load($(buffer) + (r19_other % $(128)), dtype=tl.int64) == r19_row_values) & (r19_other < r19_lane[None, :]))), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
  }

private abbrev beginCode := code.surfaceBody.take 4

private def loopCode : List ComputeStmt :=
  match (code.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ content) => content
  | _ => []

private theorem loop_layout :
    code.surfaceBody = beginCode ++
      [.forRangeDyn regs.other (.constNat 0) (.constNat width) (.constNat 1) loopCode] := rfl

private theorem source :
    code.surfaceBody = (Kernels.candidate.surfaceBody.drop 99).take 5 := rfl

private def prepare (M : Algebra Word) (s : State Word) :
    {t : State Word // run M beginCode s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, beginCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, State.scatter_regs, integralMod, ofFloat, toFloat]
  try rfl

private theorem initialized (M : Algebra Word) (s : State Word) (input : inputWords s) :
    Ready regs (prepare M s).val 0 := by
  refine ⟨input, ?_, ?_, ?_, ?_⟩
  · simp [prepare, regs, RankLoop.indexRegisters, State.setReg]
  · simp [prepare, regs, RankLoop.indexRegisters, State.setReg]
  · simp [prepare, regs, RankLoop.indexRegisters, State.setReg, inputData]
    funext i
    rw [input i.2.1]
    rfl
  · simp [prepare, regs, RankLoop.indexRegisters, State.setReg, rankWords, counted, List.range_zero, List.countP_nil]
    funext i
    rfl

private theorem initial_safe (M : Algebra Word) (s : State Word) :
    Safety.traceSafeList M caps beginCode s := by
  simp [code, beginCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, State.scatter_regs, integralMod, ofFloat,
    toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  intro offsets same lane tail
  cases same
  exact lane.isLt.trans_le (by decide +kernel)

private def update (M : Algebra Word) (cur : Nat) (s : State Word) (ready : Ready regs s cur) :
    {t : State Word // run M loopCode (s.setReg regs.other .nat [] (fun _ => cur)) = some t} := by
  have ranks := ready.ranks
  have lanes := ready.lanes
  have data := ready.data
  dsimp [regs, RankLoop.indexRegisters] at ranks lanes data
  refine ⟨?_, ?_⟩
  swap
  simp [code, loopCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, State.scatter_regs,
    integralMod, ofFloat, toFloat, regs, RankLoop.indexRegisters, ranks, lanes, data]
  try rfl

private theorem update_ready (M : Algebra Word) (cur : Nat) (inside : cur < width)
    (s : State Word) (ready : Ready regs s cur) : Ready regs (update M cur s ready).val (cur + 1) := by
  have ranks := ready.ranks
  have lanes := ready.lanes
  have data := ready.data
  have rows := ready.rows
  dsimp [regs, RankLoop.indexRegisters] at ranks lanes data rows
  refine ⟨ready.input, ?_, ?_, ?_, ?_⟩
  · simp [update, State.setReg, regs, RankLoop.indexRegisters, rows]
  · simp [update, State.setReg, regs, RankLoop.indexRegisters, lanes]
  · simp [update, State.setReg, regs, RankLoop.indexRegisters, data]
  · simp [update, State.setReg, regs, RankLoop.indexRegisters]
    funext i
    have stored := ready.input ⟨cur, inside⟩
    simp only [dataBuffer, Fin.val_mk] at stored
    simp [inputData, rankWords, counted_next, Nat.mod_eq_of_lt inside, stored,
      bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, position]

private theorem update_safe (M : Algebra Word) (cur : Nat) (inside : cur < width)
    (s : State Word) (ready : Ready regs s cur) :
    Safety.traceSafeList M caps loopCode (s.setReg regs.other .nat [] (fun _ => cur)) := by
  have ranks := ready.ranks
  have lanes := ready.lanes
  have data := ready.data
  dsimp [regs, RankLoop.indexRegisters] at ranks lanes data
  simp [code, loopCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.map, Option.bind, State.scatter_regs,
    integralMod, ofFloat, toFloat, regs, RankLoop.indexRegisters, ranks, lanes, data,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < width)) (by decide +kernel)

attribute [local irreducible] prepare update Kernels.candidate in
theorem execute (M : Algebra Word) (s : State Word) (inputs : inputWords s) :
    ∃ t, Trace M caps ((Kernels.candidate.surfaceBody.drop 99).take 5) s t ∧
      Ready regs t width := by
  let a := prepare M s
  have before : Trace M caps beginCode s a.val := ⟨a.property, initial_safe M s⟩
  have advance (cur : Nat) (u : State Word) (inside : cur < width) (h : Ready regs u cur) :
      ∃ t, Trace M caps loopCode (u.setReg regs.other .nat [] (fun _ => cur)) t ∧ Ready regs t (cur + 1) :=
    ⟨(update M cur u h).val, ⟨(update M cur u h).property, update_safe M cur inside u h⟩,
      update_ready M cur inside u h⟩
  obtain ⟨t, runRank, safeRank, ready⟩ := RankLoop.execute M regs loopCode advance 0 (by decide) a.val
    (initialized M s inputs)
  exact ⟨t, pin (pin (before.concat (Trace.rangeStmt runRank safeRank)) loop_layout.symm) source, ready⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.IndexRankSource
