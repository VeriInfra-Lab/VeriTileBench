import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalAngleCode

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace TwiceLane

def code (rows : Nat) : ComputeKernel :=
  let vto_copy_14_ptr : RegionName := "vto_copy_14"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = tl.toReal((tl.cast(r16_z, tl.int64) * tl.full([], $(2), dtype=tl.int64)))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vto_copy_14_ptr) + r16_z, r16_value)
  }

theorem source :
    (code 32).surfaceBody = ((Kernels.original.surfaceBody.drop 80).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (out : rows ≤ limits "vto_copy_14") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out


theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (out : rows ≤ limits "vto_copy_14") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vto_copy_14" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vto_copy_14" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end TwiceLane

namespace Exponent

def code (rows : Nat) : ComputeKernel :=
  let vto_copy_14_ptr : RegionName := "vto_copy_14"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(vto_copy_14_ptr) + r17_z, dtype=tl.float32) / 64.0)
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vdiv_ptr) + r17_z, r17_value)
  }

theorem source :
    (code 32).surfaceBody = ((Kernels.original.surfaceBody.drop 85).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vto_copy_14") (out : rows ≤ limits "vdiv") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vto_copy_14") (out : rows ≤ limits "vdiv") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vdiv" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vdiv" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end Exponent

namespace Power

def code (rows : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vpow_1_ptr : RegionName := "vpow_1"
  triton {
    r18_z = tl.arange($(rows))
    r18_value = tl.extra.cuda.libdevice.pow(10000.0, tl.load($(vdiv_ptr) + r18_z, dtype=tl.float32))
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(vpow_1_ptr) + r18_z, r18_value)
  }

theorem source :
    (code 32).surfaceBody = ((Kernels.original.surfaceBody.drop 90).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vdiv") (out : rows ≤ limits "vpow_1") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vdiv") (out : rows ≤ limits "vpow_1") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vpow_1" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vpow_1" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end Power

namespace Reciprocal

def code (rows : Nat) : ComputeKernel :=
  let vpow_1_ptr : RegionName := "vpow_1"
  let vreciprocal_ptr : RegionName := "vreciprocal"
  triton {
    r19_z = tl.arange($(rows))
    r19_value = 1.0 / tl.load($(vpow_1_ptr) + r19_z, dtype=tl.float32)
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(vreciprocal_ptr) + r19_z, r19_value)
  }

theorem source :
    (code 32).surfaceBody = ((Kernels.original.surfaceBody.drop 95).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vpow_1") (out : rows ≤ limits "vreciprocal") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vpow_1") (out : rows ≤ limits "vreciprocal") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vreciprocal" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vreciprocal" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end Reciprocal

namespace Frequency

def code (rows : Nat) : ComputeKernel :=
  let vreciprocal_ptr : RegionName := "vreciprocal"
  let vmul_7_ptr : RegionName := "vmul_7"
  triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(vreciprocal_ptr) + r20_z, dtype=tl.float32) * 1.0)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(vmul_7_ptr) + r20_z, r20_value)
  }

theorem source :
    (code 32).surfaceBody = ((Kernels.original.surfaceBody.drop 100).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vreciprocal") (out : rows ≤ limits "vmul_7") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 32) (read0 : 32 ≤ limits "vreciprocal") (out : rows ≤ limits "vmul_7") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vmul_7" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vmul_7" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end Frequency

namespace TokenIndex

def code (rows : Nat) : ComputeKernel :=
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.toReal(tl.cast(r21_z, tl.int64))
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(vto_copy_16_ptr) + r21_z, r21_value)
  }

theorem source :
    (code 128).surfaceBody = ((Kernels.original.surfaceBody.drop 105).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 128) (out : rows ≤ limits "vto_copy_16") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out


theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 128) (out : rows ≤ limits "vto_copy_16") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vto_copy_16" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "vto_copy_16" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end TokenIndex

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalAngleCode
