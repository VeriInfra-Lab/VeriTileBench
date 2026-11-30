import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CutLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish

open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open Positions (position width inverse)
open RankLoop (caps dataBuffer inputWords)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices Positions.inverse Positions.position

abbrev values : RegionName := "candidate_vsort_value"
abbrev indices : RegionName := "candidate_vsort_index"

private def valueCode (n : Nat) : ComputeKernel :=
  let input := dataBuffer
  let output := values
  triton {
    r18_z = tl.arange($(n))
    r18_value = tl.full([$(n)], $(0), dtype=tl.int64)
    r18_value = tl.load($(input) + tl.cast(r18_value, tl.uint32), dtype=tl.int64)
    r18_value = tl.broadcast_to(r18_value, [$(n)])
    tl.store($(output) + r18_z, r18_value)
  }

private def indexCode (n : Nat) : ComputeKernel :=
  let output := indices
  triton {
    r19_z = tl.arange($(n))
    r19_value = tl.full([$(n)], $(0), dtype=tl.int64)
    r19_value = tl.broadcast_to(r19_value, [$(n)])
    tl.store($(output) + r19_z, r19_value)
  }

private abbrev valueBody (n : Nat) := (valueCode n).surfaceBody.drop 2
private abbrev indexBody (n : Nat) := (indexCode n).surfaceBody.drop 2

private def valueExecution (n : Nat) (M : Algebra Word) (s : State Word)
    (rows : s.regs .nat [n] "r18_z" = some (fun i => i.1.val))
    (offsets : Values Word .int [n]) (loadOffsets : s.regs .int [n] "r18_value" = some offsets) :
    {t : State Word // run M (valueBody n) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [valueBody, valueCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.map, Option.bind, State.scatter_regs, rows, loadOffsets]
  try rfl

private def indexExecution (n : Nat) (M : Algebra Word) (s : State Word)
    (rows : s.regs .nat [n] "r19_z" = some (fun i => i.1.val))
    (offsets : Values Word .int [n]) (loadOffsets : s.regs .int [n] "r19_value" = some offsets) :
    {t : State Word // run M (indexBody n) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [indexBody, indexCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.map, Option.bind, State.scatter_regs, rows, loadOffsets]
  try rfl

private theorem valueSafe (n : Nat) (M : Algebra Word) (s : State Word)
    (rows : s.regs .nat [n] "r18_z" = some (fun i => i.1.val))
    (offsets : Values Word .int [n]) (loadOffsets : s.regs .int [n] "r18_value" = some offsets)
    (read : ∀ i, (integralMod .int (offsets i) 4294967296).toNat < caps dataBuffer) (write : n ≤ caps values) :
    Safety.traceSafeList M caps (valueBody n) s := by
  simp [valueBody, valueCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.map, Option.bind, State.scatter_regs, rows, loadOffsets,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  exact ⟨fun a b => read (a, b), fun i => i.isLt.trans_le write⟩

private theorem indexSafe (n : Nat) (M : Algebra Word) (s : State Word)
    (rows : s.regs .nat [n] "r19_z" = some (fun i => i.1.val))
    (offsets : Values Word .int [n]) (loadOffsets : s.regs .int [n] "r19_value" = some offsets)
    (write : n ≤ caps indices) :
    Safety.traceSafeList M caps (indexBody n) s := by
  simp [indexBody, indexCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.map, Option.bind, State.scatter_regs, rows, loadOffsets,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  intro i
  exact i.isLt.trans_le write

private theorem valueSource :
    valueBody width = (Kernels.candidate.surfaceBody.drop 96).take 3 := rfl

private theorem indexSource :
    indexBody width = (Kernels.candidate.surfaceBody.drop 107).take 2 := rfl

private def offsets : Values Word .int [width] := fun i => Int.ofNat (inverse i.1).val

private theorem inverse_address (i : Fin width) :
    (integralMod (α := Word) .int (Int.ofNat (inverse i).val) 4294967296).toNat = (inverse i).val := by
  have inside : (inverse i).val < 128 := (inverse i).isLt
  change (((inverse i).val : Int) % 4294967296).toNat = (inverse i).val
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

def sortedValues (s : State Word) : Prop :=
  ∀ i : Fin width, s.mem values i.val = Cell.mk .int (Int.ofNat i.val)

def sortedIndices (s : State Word) : Prop :=
  ∀ i : Fin width, s.mem indices i.val = Cell.mk .int (Int.ofNat (inverse i).val)

theorem valuesRun (M : Algebra Word) (s : State Word) (ready : CutLoop.Ready CutLoop.valueRegisters s width) :
    ∃ t, Trace M caps ((Kernels.candidate.surfaceBody.drop 96).take 3) s t ∧ sortedValues t ∧
      ∀ r i, r ≠ values → t.mem r i = s.mem r i := by
  have loc : s.regs .int [width] "r18_value" = some offsets :=
    CutLoop.inverse_buffer _ _ ready
  have rows : s.regs .nat [width] "r18_z" = some (fun i => i.1.val) := ready.rows
  let t := valueExecution width M s rows offsets loc
  have read : ∀ i, (integralMod .int (offsets i) 4294967296).toNat < caps dataBuffer := by
    intro i
    simpa only [offsets, inverse_address] using (inverse i.1).isLt.trans_le (show width ≤ caps dataBuffer by decide +kernel)
  refine ⟨t.val, pin ⟨t.property, valueSafe width M s rows offsets loc read (by decide +kernel)⟩ valueSource,
    ?_, ?_⟩
  · intro i
    simp only [t, valueExecution]
    rw [dense_read]
    have cell := ready.input (inverse i)
    simp only [offsets, inverse_address]
    change Cell.mk .int ((s.mem dataBuffer (inverse i).val).read .int) = _
    rw [cell, Cell.read_same]
    exact congrArg (Cell.mk .int) (Positions.selected i (inverse i) |>.mpr rfl)
  · intro r i outside
    simp only [t, valueExecution]
    exact dense_frame width values _ _ r i (Or.inl outside)

theorem indicesRun (M : Algebra Word) (s : State Word) (ready : CutLoop.Ready CutLoop.indexRegisters s width) :
    ∃ t, Trace M caps ((Kernels.candidate.surfaceBody.drop 107).take 2) s t ∧ sortedIndices t ∧
      ∀ r i, r ≠ indices → t.mem r i = s.mem r i := by
  have loc : s.regs .int [width] "r19_value" = some offsets :=
    CutLoop.inverse_buffer _ _ ready
  have rows : s.regs .nat [width] "r19_z" = some (fun i => i.1.val) := ready.rows
  let t := indexExecution width M s rows offsets loc
  refine ⟨t.val, pin ⟨t.property, indexSafe width M s rows offsets loc (by decide +kernel)⟩ indexSource, ?_, ?_⟩
  · intro i
    simp only [t, indexExecution]
    rw [dense_read]
    rfl
  · intro r i outside
    simp only [t, indexExecution]
    exact dense_frame width indices _ _ r i (Or.inl outside)

#axiomsClean valuesRun
#axiomsClean indicesRun

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish
