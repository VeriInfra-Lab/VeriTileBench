import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Gradient

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def originalCoefficientSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r35_z = tl.arange($(rows))
    r35_value = (tl.load($(input) + ((((((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))) / $(128)) % $(4)) * $(16)) + (r35_z % $(16))), dtype=tl.float32) * tl.where(tl.load($(second) + ((r35_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(rows)])
    tl.store($(output) + r35_z, r35_value)
  }

theorem originalCoefficient_source :
    original35.surfaceBody = (originalCoefficientSource 512 "vmul_6" "vbitwise_not" "vmul_7").surfaceBody := rfl

def originalCoefficientRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalCoefficientSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalCoefficientSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalCoefficient_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 64 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalCoefficientSource rows input second output).surfaceBody s := by
  simp [originalCoefficientSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 64) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 32) secondBound

theorem originalCoefficient_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalCoefficientRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [originalCoefficientRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalCoefficient_source
#axiomsClean originalCoefficient_safe
#axiomsClean originalCoefficient_frame

def originalFirstDivideSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r36_z = tl.arange($(rows))
    r36_value = (tl.load($(input) + ((((r36_z / $(16)) % $(32)) * $(16)) + (r36_z % $(16))), dtype=tl.float32) / tl.load($(second) + ((r36_z / $(16)) % $(32)), dtype=tl.float32))
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(output) + r36_z, r36_value)
  }

theorem originalFirstDivide_source :
    original36.surfaceBody = (originalFirstDivideSource 512 "vsigmoid" "vadd" "vdiv_4").surfaceBody := rfl

def originalFirstDivideRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalFirstDivideSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalFirstDivideSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalFirstDivide_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalFirstDivideSource rows input second output).surfaceBody s := by
  simp [originalFirstDivideSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 32) secondBound

theorem originalFirstDivide_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalFirstDivideRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [originalFirstDivideRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalFirstDivide_source
#axiomsClean originalFirstDivide_safe
#axiomsClean originalFirstDivide_frame

def originalSecondDivideSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r37_z = tl.arange($(rows))
    r37_value = (tl.load($(input) + ((((r37_z / $(16)) % $(32)) * $(16)) + (r37_z % $(16))), dtype=tl.float32) / tl.load($(second) + ((r37_z / $(16)) % $(32)), dtype=tl.float32))
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(rows)])
    tl.store($(output) + r37_z, r37_value)
  }

theorem originalSecondDivide_source :
    original37.surfaceBody = (originalSecondDivideSource 512 "vdiv_4" "vadd" "vdiv_5").surfaceBody := rfl

def originalSecondDivideRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalSecondDivideSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalSecondDivideSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalSecondDivide_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalSecondDivideSource rows input second output).surfaceBody s := by
  simp [originalSecondDivideSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 32) secondBound

theorem originalSecondDivide_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalSecondDivideRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [originalSecondDivideRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalSecondDivide_source
#axiomsClean originalSecondDivide_safe
#axiomsClean originalSecondDivide_frame

def originalNegativeSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r38_z = tl.arange($(rows))
    r38_value = -tl.load($(input) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32)
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(output) + r38_z, r38_value)
  }

theorem originalNegative_source :
    original38.surfaceBody = (originalNegativeSource 512 "vmul_7" "vneg").surfaceBody := rfl

def originalNegativeRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalNegativeSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalNegativeSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalNegative_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalNegativeSource rows input output).surfaceBody s := by
  simp [originalNegativeSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound

theorem originalNegative_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalNegativeRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [originalNegativeRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalNegative_source
#axiomsClean originalNegative_safe
#axiomsClean originalNegative_frame

def originalNegativeProductSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r39_z = tl.arange($(rows))
    r39_value = (tl.load($(input) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32) * tl.load($(second) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32))
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(output) + r39_z, r39_value)
  }

theorem originalNegativeProduct_source :
    original39.surfaceBody = (originalNegativeProductSource 512 "vneg" "vdiv_5" "vmul_8").surfaceBody := rfl

def originalNegativeProductRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalNegativeProductSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalNegativeProductSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalNegativeProduct_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 512 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalNegativeProductSource rows input second output).surfaceBody s := by
  simp [originalNegativeProductSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) secondBound

theorem originalNegativeProduct_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalNegativeProductRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [originalNegativeProductRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalNegativeProduct_source
#axiomsClean originalNegativeProduct_safe
#axiomsClean originalNegativeProduct_frame

def originalDirectDivideSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r40_z = tl.arange($(rows))
    r40_value = (tl.load($(input) + ((((r40_z / $(16)) % $(32)) * $(16)) + (r40_z % $(16))), dtype=tl.float32) / tl.load($(second) + ((r40_z / $(16)) % $(32)), dtype=tl.float32))
    r40_value = r40_value.to(tl.float32)
    r40_value = tl.broadcast_to(r40_value, [$(rows)])
    tl.store($(output) + r40_z, r40_value)
  }

theorem originalDirectDivide_source :
    original40.surfaceBody = (originalDirectDivideSource 512 "vmul_7" "vadd" "vdiv_6").surfaceBody := rfl

def originalDirectDivideRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalDirectDivideSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalDirectDivideSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalDirectDivide_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalDirectDivideSource rows input second output).surfaceBody s := by
  simp [originalDirectDivideSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 32) secondBound

theorem originalDirectDivide_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalDirectDivideRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [originalDirectDivideRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalDirectDivide_source
#axiomsClean originalDirectDivide_safe
#axiomsClean originalDirectDivide_frame

def originalCombineSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r42_z = tl.arange($(rows))
    r42_value = (tl.load($(input) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32) + tl.load($(second) + ((r42_z / $(16)) % $(32)), dtype=tl.float32))
    r42_value = r42_value.to(tl.float32)
    r42_value = tl.broadcast_to(r42_value, [$(rows)])
    tl.store($(output) + r42_z, r42_value)
  }

theorem originalCombine_source :
    original42.surfaceBody = (originalCombineSource 512 "vdiv_6" "vsum_6" "vadd_1").surfaceBody := rfl

def originalCombineRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalCombineSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalCombineSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalCombine_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalCombineSource rows input second output).surfaceBody s := by
  simp [originalCombineSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 32) secondBound

theorem originalCombine_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalCombineRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [originalCombineRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalCombine_source
#axiomsClean originalCombine_safe
#axiomsClean originalCombine_frame

def originalSigmoidBackwardSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r43_z = tl.arange($(rows))
    r43_value = (tl.load($(input) + ((((r43_z / $(16)) % $(32)) * $(16)) + (r43_z % $(16))), dtype=tl.float32) * tl.load($(second) + ((((r43_z / $(16)) % $(32)) * $(16)) + (r43_z % $(16))), dtype=tl.float32) * ($(1) - tl.load($(second) + ((((r43_z / $(16)) % $(32)) * $(16)) + (r43_z % $(16))), dtype=tl.float32)))
    r43_value = r43_value.to(tl.float32)
    r43_value = tl.broadcast_to(r43_value, [$(rows)])
    tl.store($(output) + r43_z, r43_value)
  }

theorem originalSigmoidBackward_source :
    original43.surfaceBody = (originalSigmoidBackwardSource 512 "vadd_1" "vsigmoid" "vsigmoid_backward").surfaceBody := rfl

def originalSigmoidBackwardRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalSigmoidBackwardSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalSigmoidBackwardSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalSigmoidBackward_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 512 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalSigmoidBackwardSource rows input second output).surfaceBody s := by
  simp [originalSigmoidBackwardSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) secondBound

theorem originalSigmoidBackward_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalSigmoidBackwardRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [originalSigmoidBackwardRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalSigmoidBackward_source
#axiomsClean originalSigmoidBackward_safe
#axiomsClean originalSigmoidBackward_frame

def originalNarrowSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r44_z = tl.arange($(rows))
    r44_value = tl.load($(input) + ((((r44_z / $(16)) % $(32)) * $(16)) + (r44_z % $(16))), dtype=tl.float32)
    r44_value = r44_value.to(tl.bfloat16)
    r44_value = tl.broadcast_to(r44_value, [$(rows)])
    tl.store($(output) + r44_z, r44_value)
  }

theorem originalNarrow_source :
    original44.surfaceBody = (originalNarrowSource 512 "vsigmoid_backward" "vto_copy_5").surfaceBody := rfl

def originalNarrowRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalNarrowSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalNarrowSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalNarrow_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalNarrowSource rows input output).surfaceBody s := by
  simp [originalNarrowSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound

theorem originalNarrow_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalNarrowRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [originalNarrowRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalNarrow_source
#axiomsClean originalNarrow_safe
#axiomsClean originalNarrow_frame

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Gradient
