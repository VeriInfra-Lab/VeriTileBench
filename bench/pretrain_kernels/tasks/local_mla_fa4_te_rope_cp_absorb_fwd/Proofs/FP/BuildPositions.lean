import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RankLoop

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions

open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body)
open RankLoop (dataBuffer inputWords)
open Positions (width position ordinal)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices Positions.position Positions.ordinal

abbrev joined : RegionName := "candidate_vcat"
abbrev shifted : RegionName := "candidate_vadd_2"
abbrev indexed : RegionName := "candidate_vindex"
abbrev unshifted : RegionName := "candidate_vsub_8"

def startPosition (i : Nat) : Int :=
  if i < 48 then Int.ofNat i else if i < 64 then Int.ofNat (i - 48) else Int.ofNat (i - 64)

def startsAt (s : State Word) : Prop :=
  ∀ i : Fin width, s.mem joined i.val = Cell.mk .int (startPosition i.val)
def shiftedAt (s : State Word) : Prop :=
  ∀ i : Fin width, s.mem shifted i.val = Cell.mk .int (startPosition i.val + 2)
def indexedAt (s : State Word) : Prop :=
  ∀ i : Fin width, s.mem indexed i.val = Cell.mk .int (startPosition (ordinal i).val + 2)
def unshiftedAt (s : State Word) : Prop :=
  ∀ i : Fin width, s.mem unshifted i.val = Cell.mk .int (startPosition (ordinal i).val)

private theorem index_word (i : Fin width) :
    (position i).tmod 128 = Int.ofNat (ordinal i).val := by
  have table : ∀ i : Fin width,
    (WitnessInput.positions.getD i.val 0).tmod 128 =
      Int.ofNat (WitnessInput.positions.getD i.val 0).toNat := by decide +kernel
  simpa only [Positions.position, Positions.ordinal] using table i

theorem signed_remainder (x : Int) :
    x - (if x < 0 then -(128 * (-x / 128)) else 128 * (x / 128)) = x.tmod 128 := by
  rw [Int.tmod_def]
  by_cases neg : x < 0
  · rw [if_pos neg, ← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -x by omega), Int.neg_tdiv]
    simp only [Int.mul_neg, Int.neg_neg]
  · rw [if_neg neg, Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ x by omega)]

namespace concatenate

private def code (n : Nat) : ComputeKernel := triton {
    r16_z = tl.arange($(n))
    r16_value = tl.where(r16_z < $(48), tl.cast((r16_z - $(0)), tl.int64), tl.where(r16_z < $(64), tl.cast((r16_z - $(48)), tl.int64), tl.cast((r16_z - $(64)), tl.int64)))
    r16_value = tl.broadcast_to(r16_value, [$(n)])
    tl.store($(joined) + r16_z, r16_value)
  }

private theorem bound_source (reuse : Bool) : (code width).surfaceBody = slice (body reuse) 80 4 := by
  cases reuse <;> rfl

private def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run M (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (s : State Word) (caps : RegionName → Nat)
    (write : n ≤ caps joined) :
    Safety.traceSafeList M caps (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word)  :
    ∃ t, Trace M (limits reuse) (slice (body reuse) 80 4) s t ∧ startsAt t ∧
      ∀ r i, r ≠ joined → t.mem r i = s.mem r i := by
  let t := evaluate M width s
  have traceSafe := safe M width s (limits reuse) (by cases reuse <;> decide +kernel)
  refine ⟨t.val, pin ⟨t.property, traceSafe⟩ (bound_source reuse), ?_, ?_⟩
  · intro i
    simp only [t, evaluate]
    rw [dense_read]
    simp only [startPosition, bop, Broadcast.leftIndex, Broadcast.rightIndex, natLt]
    rfl
  · intro r i elsewhere
    simp only [t, evaluate]
    exact dense_frame width joined _ _ r i (Or.inl elsewhere)

#axiomsClean execute

end concatenate

namespace addOffset

private def code (n : Nat) : ComputeKernel := triton {
    r17_z = tl.arange($(n))
    r17_value = (tl.load($(joined) + r17_z, dtype=tl.int64) + tl.full([], $(2), dtype=tl.int64))
    r17_value = tl.broadcast_to(r17_value, [$(n)])
    tl.store($(shifted) + r17_z, r17_value)
  }

private theorem bound_source (reuse : Bool) : (code width).surfaceBody = slice (body reuse) 84 4 := by
  cases reuse <;> rfl

private def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run M (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (s : State Word) (caps : RegionName → Nat)
    (read0 : n ≤ caps joined) (write : n ≤ caps shifted) :
    Safety.traceSafeList M caps (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact i.isLt.trans_le read0

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) (input : startsAt s) :
    ∃ t, Trace M (limits reuse) (slice (body reuse) 84 4) s t ∧ shiftedAt t ∧
      ∀ r i, r ≠ shifted → t.mem r i = s.mem r i := by
  let t := evaluate M width s
  have traceSafe := safe M width s (limits reuse) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)
  refine ⟨t.val, pin ⟨t.property, traceSafe⟩ (bound_source reuse), ?_, ?_⟩
  · intro i
    simp only [t, evaluate]
    rw [dense_read]
    have cell := input i
    change Cell.mk .int ((s.mem joined i.val).read .int + 2) = _
    rw [cell, Cell.read_same]
  · intro r i elsewhere
    simp only [t, evaluate]
    exact dense_frame width shifted _ _ r i (Or.inl elsewhere)

#axiomsClean execute

end addOffset

namespace gather

private def code (n : Nat) : ComputeKernel := triton {
    r20_z = tl.arange($(n))
    r20_value = tl.load($(shifted) + (tl.load($(dataBuffer) + r20_z, dtype=tl.int64) % $(128)), dtype=tl.int64)
    r20_value = tl.broadcast_to(r20_value, [$(n)])
    tl.store($(indexed) + r20_z, r20_value)
  }

private theorem bound_source (reuse : Bool) : (code width).surfaceBody = slice (body reuse) 109 4 := by
  cases reuse <;> rfl

private def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run M (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (s : State Word) (caps : RegionName → Nat)
    (read0 : n ≤ caps dataBuffer) (read1 : width ≤ caps shifted) (write : n ≤ caps indexed) :
    Safety.traceSafeList M caps (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact i.isLt.trans_le read0
    | simp only [signed_remainder]
      have hi := Int.tmod_lt_of_pos ((s.mem dataBuffer i.val).read .int)
        (show (128 : Int) > 0 by decide)
      have bound : (((s.mem dataBuffer i.val).read .int).tmod 128).toNat < width := by
        change (((s.mem dataBuffer i.val).read .int).tmod 128).toNat < 128
        omega
      exact bound.trans_le read1

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) (input : shiftedAt s) (positions : inputWords s) :
    ∃ t, Trace M (limits reuse) (slice (body reuse) 109 4) s t ∧ indexedAt t ∧
      ∀ r i, r ≠ indexed → t.mem r i = s.mem r i := by
  let t := evaluate M width s
  have traceSafe := safe M width s (limits reuse) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)
  refine ⟨t.val, pin ⟨t.property, traceSafe⟩ (bound_source reuse), ?_, ?_⟩
  · intro i
    simp only [t, evaluate]
    rw [dense_read]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, signed_remainder]
    change Cell.mk .int ((s.mem shifted ((s.mem dataBuffer i.val).read .int |>.tmod 128).toNat).read .int) = _
    rw [positions i, Cell.read_same, index_word]
    change Cell.mk .int ((s.mem shifted (ordinal i).val).read .int) = _
    rw [input (ordinal i), Cell.read_same]
  · intro r i elsewhere
    simp only [t, evaluate]
    exact dense_frame width indexed _ _ r i (Or.inl elsewhere)

#axiomsClean execute

end gather

namespace subtractOffset

private def code (n : Nat) : ComputeKernel := triton {
    r21_z = tl.arange($(n))
    r21_value = (tl.load($(indexed) + r21_z, dtype=tl.int64) - tl.full([], $(2), dtype=tl.int64))
    r21_value = tl.broadcast_to(r21_value, [$(n)])
    tl.store($(unshifted) + r21_z, r21_value)
  }

private theorem bound_source (reuse : Bool) : (code width).surfaceBody = slice (body reuse) 113 4 := by
  cases reuse <;> rfl

private def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run M (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (s : State Word) (caps : RegionName → Nat)
    (read0 : n ≤ caps indexed) (write : n ≤ caps unshifted) :
    Safety.traceSafeList M caps (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, natLt, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex,
    Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact i.isLt.trans_le read0

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) (input : indexedAt s) :
    ∃ t, Trace M (limits reuse) (slice (body reuse) 113 4) s t ∧ unshiftedAt t ∧
      ∀ r i, r ≠ unshifted → t.mem r i = s.mem r i := by
  let t := evaluate M width s
  have traceSafe := safe M width s (limits reuse) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)
  refine ⟨t.val, pin ⟨t.property, traceSafe⟩ (bound_source reuse), ?_, ?_⟩
  · intro i
    simp only [t, evaluate]
    rw [dense_read]
    change Cell.mk .int ((s.mem indexed i.val).read .int - 2) = _
    rw [input i, Cell.read_same]
    simp
  · intro r i elsewhere
    simp only [t, evaluate]
    exact dense_frame width unshifted _ _ r i (Or.inl elsewhere)

#axiomsClean execute

end subtractOffset

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions
