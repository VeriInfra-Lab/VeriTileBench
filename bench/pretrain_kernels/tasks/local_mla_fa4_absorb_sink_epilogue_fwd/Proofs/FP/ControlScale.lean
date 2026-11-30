import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ControlScale

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem ieee_eq (rest : Algebra Word) (precision : Option ComputeDType) :
    (model rest).compareEq precision .real =
      some (fun x y => FP.eq .ieeeValue x.f32 y.f32) := rfl

namespace LogitsIsNegInf

def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_visneginf_ptr : RegionName := "candidate_visneginf"
  triton {
    r90_z = tl.arange($(rows))
    r90_value = (tl.load($(candidate_vcat_3_ptr) + ((((r90_z / $(8)) % $(256)) * $(8)) + (r90_z % $(8))), dtype=tl.float32) == -inf)
    r90_value = tl.broadcast_to(r90_value, [$(rows)])
    tl.store($(candidate_visneginf_ptr) + r90_z, r90_value)
  }

theorem source :
    (code 2048).surfaceBody = ((Kernels.candidate.surfaceBody.drop 488).take 4) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_vcat_3") (out : rows ≤ limits "candidate_visneginf") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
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
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_vcat_3") (out : rows ≤ limits "candidate_visneginf") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_visneginf" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_visneginf" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end LogitsIsNegInf

namespace ScaleIsNegInf

def code (rows : Nat) : ComputeKernel :=
  let candidate_vlogaddexp_ptr : RegionName := "candidate_vlogaddexp"
  let candidate_visneginf_1_ptr : RegionName := "candidate_visneginf_1"
  triton {
    r91_z = tl.arange($(rows))
    r91_value = (tl.load($(candidate_vlogaddexp_ptr) + ((((r91_z / $(8)) % $(256)) * $(8)) + (r91_z % $(8))), dtype=tl.float32) == -inf)
    r91_value = tl.broadcast_to(r91_value, [$(rows)])
    tl.store($(candidate_visneginf_1_ptr) + r91_z, r91_value)
  }

theorem source :
    (code 2048).surfaceBody = ((Kernels.candidate.surfaceBody.drop 492).take 4) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_vlogaddexp") (out : rows ≤ limits "candidate_visneginf_1") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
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
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_vlogaddexp") (out : rows ≤ limits "candidate_visneginf_1") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_visneginf_1" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_visneginf_1" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end ScaleIsNegInf

namespace BothNegInf

def code (rows : Nat) : ComputeKernel :=
  let candidate_visneginf_ptr : RegionName := "candidate_visneginf"
  let candidate_visneginf_1_ptr : RegionName := "candidate_visneginf_1"
  let candidate_vbitwise_and_ptr : RegionName := "candidate_vbitwise_and"
  triton {
    r92_z = tl.arange($(rows))
    r92_value = (tl.load($(candidate_visneginf_ptr) + ((((r92_z / $(8)) % $(256)) * $(8)) + (r92_z % $(8))), dtype=tl.int1) & tl.load($(candidate_visneginf_1_ptr) + ((((r92_z / $(8)) % $(256)) * $(8)) + (r92_z % $(8))), dtype=tl.int1))
    r92_value = tl.broadcast_to(r92_value, [$(rows)])
    tl.store($(candidate_vbitwise_and_ptr) + r92_z, r92_value)
  }

theorem source :
    (code 2048).surfaceBody = ((Kernels.candidate.surfaceBody.drop 496).take 4) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_visneginf") (read1 : 2048 ≤ limits "candidate_visneginf_1") (out : rows ≤ limits "candidate_vbitwise_and") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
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
    | exact Nat.lt_of_lt_of_le (by omega) read1

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_visneginf") (read1 : 2048 ≤ limits "candidate_visneginf_1") (out : rows ≤ limits "candidate_vbitwise_and") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vbitwise_and" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vbitwise_and" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end BothNegInf

namespace PickScale

def code (rows : Nat) : ComputeKernel :=
  let candidate_vbitwise_and_ptr : RegionName := "candidate_vbitwise_and"
  let candidate_vexp_ptr : RegionName := "candidate_vexp"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r93_z = tl.arange($(rows))
    r93_value = tl.where(tl.load($(candidate_vbitwise_and_ptr) + ((((r93_z / $(8)) % $(256)) * $(8)) + (r93_z % $(8))), dtype=tl.int1), 1.0, tl.load($(candidate_vexp_ptr) + ((((r93_z / $(8)) % $(256)) * $(8)) + (r93_z % $(8))), dtype=tl.float32))
    r93_value = r93_value.to(tl.float32)
    r93_value = tl.broadcast_to(r93_value, [$(rows)])
    tl.store($(candidate_vwhere_ptr) + r93_z, r93_value)
  }

theorem source :
    (code 2048).surfaceBody = ((Kernels.candidate.surfaceBody.drop 500).take 5) := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_vbitwise_and") (read1 : 2048 ≤ limits "candidate_vexp") (out : rows ≤ limits "candidate_vwhere") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, ieee_eq, numericEq, numericLe, numericLt, bop, store, Region.cast,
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
    | exact Nat.lt_of_lt_of_le (by omega) read1

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 2048) (read0 : 2048 ≤ limits "candidate_vbitwise_and") (read1 : 2048 ≤ limits "candidate_vexp") (out : rows ≤ limits "candidate_vwhere") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 read1 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vwhere" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vwhere" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end PickScale

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ControlScale
