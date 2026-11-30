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

def candidateCoefficientSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r33_z = tl.arange($(rows))
    r33_value = (tl.load($(input) + ((((((((r33_z / $(16)) % $(32)) * $(16)) + (r33_z % $(16))) / $(128)) % $(4)) * $(16)) + (r33_z % $(16))), dtype=tl.float32) * tl.where(tl.load($(second) + ((r33_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(output) + r33_z, r33_value)
  }

theorem candidateCoefficient_source :
    candidate33.surfaceBody = (candidateCoefficientSource 512 "candidate_vmul_6" "candidate_vbitwise_not" "candidate_vmul_7").surfaceBody := rfl

def candidateCoefficientRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateCoefficientSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateCoefficientSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateCoefficient_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 64 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateCoefficientSource rows input second output).surfaceBody s := by
  simp [candidateCoefficientSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem candidateCoefficient_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateCoefficientRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [candidateCoefficientRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateCoefficient_source
#axiomsClean candidateCoefficient_safe
#axiomsClean candidateCoefficient_frame

def candidateFirstDivideSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r34_z = tl.arange($(rows))
    r34_value = (tl.load($(input) + ((((r34_z / $(16)) % $(32)) * $(16)) + (r34_z % $(16))), dtype=tl.float32) / tl.load($(second) + ((r34_z / $(16)) % $(32)), dtype=tl.float32))
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(rows)])
    tl.store($(output) + r34_z, r34_value)
  }

theorem candidateFirstDivide_source :
    candidate34.surfaceBody = (candidateFirstDivideSource 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv_4").surfaceBody := rfl

def candidateFirstDivideRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateFirstDivideSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateFirstDivideSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateFirstDivide_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateFirstDivideSource rows input second output).surfaceBody s := by
  simp [candidateFirstDivideSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem candidateFirstDivide_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateFirstDivideRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [candidateFirstDivideRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateFirstDivide_source
#axiomsClean candidateFirstDivide_safe
#axiomsClean candidateFirstDivide_frame

def candidateSecondDivideSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r35_z = tl.arange($(rows))
    r35_value = (tl.load($(input) + ((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))), dtype=tl.float32) / tl.load($(second) + ((r35_z / $(16)) % $(32)), dtype=tl.float32))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(rows)])
    tl.store($(output) + r35_z, r35_value)
  }

theorem candidateSecondDivide_source :
    candidate35.surfaceBody = (candidateSecondDivideSource 512 "candidate_vdiv_4" "candidate_vadd" "candidate_vdiv_5").surfaceBody := rfl

def candidateSecondDivideRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateSecondDivideSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateSecondDivideSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateSecondDivide_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateSecondDivideSource rows input second output).surfaceBody s := by
  simp [candidateSecondDivideSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem candidateSecondDivide_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateSecondDivideRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [candidateSecondDivideRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateSecondDivide_source
#axiomsClean candidateSecondDivide_safe
#axiomsClean candidateSecondDivide_frame

def candidateNegativeSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r36_z = tl.arange($(rows))
    r36_value = -tl.load($(input) + ((((r36_z / $(16)) % $(32)) * $(16)) + (r36_z % $(16))), dtype=tl.float32)
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(rows)])
    tl.store($(output) + r36_z, r36_value)
  }

theorem candidateNegative_source :
    candidate36.surfaceBody = (candidateNegativeSource 512 "candidate_vmul_7" "candidate_vneg").surfaceBody := rfl

def candidateNegativeRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateNegativeSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateNegativeSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateNegative_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateNegativeSource rows input output).surfaceBody s := by
  simp [candidateNegativeSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound

theorem candidateNegative_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateNegativeRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [candidateNegativeRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateNegative_source
#axiomsClean candidateNegative_safe
#axiomsClean candidateNegative_frame

def candidateNegativeProductSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r37_z = tl.arange($(rows))
    r37_value = (tl.load($(input) + ((((r37_z / $(16)) % $(32)) * $(16)) + (r37_z % $(16))), dtype=tl.float32) * tl.load($(second) + ((((r37_z / $(16)) % $(32)) * $(16)) + (r37_z % $(16))), dtype=tl.float32))
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(rows)])
    tl.store($(output) + r37_z, r37_value)
  }

theorem candidateNegativeProduct_source :
    candidate37.surfaceBody = (candidateNegativeProductSource 512 "candidate_vneg" "candidate_vdiv_5" "candidate_vmul_8").surfaceBody := rfl

def candidateNegativeProductRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateNegativeProductSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateNegativeProductSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateNegativeProduct_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 512 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateNegativeProductSource rows input second output).surfaceBody s := by
  simp [candidateNegativeProductSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem candidateNegativeProduct_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateNegativeProductRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [candidateNegativeProductRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateNegativeProduct_source
#axiomsClean candidateNegativeProduct_safe
#axiomsClean candidateNegativeProduct_frame

def candidateDirectDivideSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r38_z = tl.arange($(rows))
    r38_value = (tl.load($(input) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32) / tl.load($(second) + ((r38_z / $(16)) % $(32)), dtype=tl.float32))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(output) + r38_z, r38_value)
  }

theorem candidateDirectDivide_source :
    candidate38.surfaceBody = (candidateDirectDivideSource 512 "candidate_vmul_7" "candidate_vadd" "candidate_vdiv_6").surfaceBody := rfl

def candidateDirectDivideRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateDirectDivideSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateDirectDivideSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateDirectDivide_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateDirectDivideSource rows input second output).surfaceBody s := by
  simp [candidateDirectDivideSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem candidateDirectDivide_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateDirectDivideRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [candidateDirectDivideRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateDirectDivide_source
#axiomsClean candidateDirectDivide_safe
#axiomsClean candidateDirectDivide_frame

def candidateCombineSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r40_z = tl.arange($(rows))
    r40_value = (tl.load($(input) + ((((r40_z / $(16)) % $(32)) * $(16)) + (r40_z % $(16))), dtype=tl.float32) + tl.load($(second) + ((r40_z / $(16)) % $(32)), dtype=tl.float32))
    r40_value = r40_value.to(tl.float32)
    r40_value = tl.broadcast_to(r40_value, [$(rows)])
    tl.store($(output) + r40_z, r40_value)
  }

theorem candidateCombine_source :
    candidate40.surfaceBody = (candidateCombineSource 512 "candidate_vdiv_6" "candidate_vsum_6" "candidate_vadd_1").surfaceBody := rfl

def candidateCombineRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateCombineSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateCombineSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateCombine_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 32 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateCombineSource rows input second output).surfaceBody s := by
  simp [candidateCombineSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem candidateCombine_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateCombineRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [candidateCombineRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateCombine_source
#axiomsClean candidateCombine_safe
#axiomsClean candidateCombine_frame

def candidateSigmoidBackwardSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r41_z = tl.arange($(rows))
    r41_value = (tl.load($(input) + ((((r41_z / $(16)) % $(32)) * $(16)) + (r41_z % $(16))), dtype=tl.float32) * tl.load($(second) + ((((r41_z / $(16)) % $(32)) * $(16)) + (r41_z % $(16))), dtype=tl.float32) * ($(1) - tl.load($(second) + ((((r41_z / $(16)) % $(32)) * $(16)) + (r41_z % $(16))), dtype=tl.float32)))
    r41_value = r41_value.to(tl.float32)
    r41_value = tl.broadcast_to(r41_value, [$(rows)])
    tl.store($(output) + r41_z, r41_value)
  }

theorem candidateSigmoidBackward_source :
    candidate41.surfaceBody = (candidateSigmoidBackwardSource 512 "candidate_vadd_1" "candidate_vsigmoid" "candidate_vsigmoid_backward").surfaceBody := rfl

def candidateSigmoidBackwardRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateSigmoidBackwardSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateSigmoidBackwardSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateSigmoidBackward_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (secondBound : 512 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateSigmoidBackwardSource rows input second output).surfaceBody s := by
  simp [candidateSigmoidBackwardSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem candidateSigmoidBackward_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateSigmoidBackwardRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [candidateSigmoidBackwardRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateSigmoidBackward_source
#axiomsClean candidateSigmoidBackward_safe
#axiomsClean candidateSigmoidBackward_frame

def candidateNarrowSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r42_z = tl.arange($(rows))
    r42_value = tl.load($(input) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32)
    r42_value = r42_value.to(tl.bfloat16)
    r42_value = tl.broadcast_to(r42_value, [$(rows)])
    tl.store($(output) + r42_z, r42_value)
  }

theorem candidateNarrow_source :
    candidate42.surfaceBody = (candidateNarrowSource 512 "candidate_vsigmoid_backward" "candidate_vto_copy_3").surfaceBody := rfl

def candidateNarrowRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateNarrowSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateNarrowSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateNarrow_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateNarrowSource rows input output).surfaceBody s := by
  simp [candidateNarrowSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound

theorem candidateNarrow_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateNarrowRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [candidateNarrowRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateNarrow_source
#axiomsClean candidateNarrow_safe
#axiomsClean candidateNarrow_frame

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Gradient
