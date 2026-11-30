import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Weights

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def countTimesSquaredSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r26_z = tl.arange($(rows))
    r26_value = (tl.toReal(tl.load($(input) + ((((r26_z / $(16)) % $(4)) * $(16)) + (r26_z % $(16))), dtype=tl.int64)) * tl.load($(second) + ((r26_z / $(16)) % $(4)), dtype=tl.float32))
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(output) + r26_z, r26_value)
  }

theorem countTimesSquared_source :
    original26.surfaceBody = (countTimesSquaredSource 64 "vsum_2" "vto_copy_4" "vmul_2").surfaceBody := rfl

def countTimesSquaredRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (countTimesSquaredSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [countTimesSquaredSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem countTimesSquared_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 64 ≤ bounds input) (secondBound : 4 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (countTimesSquaredSource rows input second output).surfaceBody s := by
  simp [countTimesSquaredSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 64) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 4) secondBound

theorem countTimesSquared_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (countTimesSquaredRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [countTimesSquaredRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean countTimesSquared_source
#axiomsClean countTimesSquared_safe
#axiomsClean countTimesSquared_frame

def combineExpertProbabilitiesSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r28_z = tl.arange($(rows))
    r28_value = (tl.load($(input) + r28_z, dtype=tl.float32) * tl.load($(second) + ((((r28_z / $(16)) % $(4)) * $(16)) + (r28_z % $(16))), dtype=tl.float32))
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(output) + r28_z, r28_value)
  }

theorem combineExpertProbabilities_source :
    original28.surfaceBody = (combineExpertProbabilitiesSource 64 "vsum_4" "vmul_2" "vmul_3").surfaceBody := rfl

def combineExpertProbabilitiesRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (combineExpertProbabilitiesSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [combineExpertProbabilitiesSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem combineExpertProbabilities_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input) (secondBound : 64 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (combineExpertProbabilitiesSource rows input second output).surfaceBody s := by
  simp [combineExpertProbabilitiesSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact i.isLt.trans_le inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 64) secondBound

theorem combineExpertProbabilities_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (combineExpertProbabilitiesRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [combineExpertProbabilitiesRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean combineExpertProbabilities_source
#axiomsClean combineExpertProbabilities_safe
#axiomsClean combineExpertProbabilities_frame

def sumWeightedExpertsSource (input output : RegionName) : ComputeKernel := triton {
    r29_z = tl.arange($(1))
    r29_lane = tl.arange($(64))
    r29_value = tl.sum(tl.load($(input) + r29_lane[None, :], dtype=tl.float32), axis=1)
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(1)])
    tl.store($(output) + r29_z, r29_value)
  }

theorem sumWeightedExperts_source :
    original29.surfaceBody = (sumWeightedExpertsSource "vmul_3" "vsum_5").surfaceBody := rfl

def sumWeightedExpertsRun (rest : Algebra Word) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (sumWeightedExpertsSource input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [sumWeightedExpertsSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity, model, arithmeticModel,
    withWitnessSigmoid, PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem sumWeightedExperts_safe (rest : Algebra Word) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 64 ≤ bounds input)
    (outputBound : 1 ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (sumWeightedExpertsSource input output).surfaceBody s := by
  simp [sumWeightedExpertsSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity, model, arithmeticModel,
    withWitnessSigmoid, PermuteProbabilityPair.model, PermutePair.profile]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 64) inputBound

theorem sumWeightedExperts_frame (rest : Algebra Word) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ 1 ≤ off) :
    (sumWeightedExpertsRun rest input output s).val.mem r off = s.mem r off := by
  simp only [sumWeightedExpertsRun]
  rw [show TileShape.allIndices [1] = [(⟨0, by decide⟩, PUnit.unit)] by decide +kernel]
  simp only [List.foldl_cons, List.foldl_nil]
  apply State.write_other
  exact outside.elim Or.inl (fun h => Or.inr (by omega))

#axiomsClean sumWeightedExperts_source
#axiomsClean sumWeightedExperts_safe
#axiomsClean sumWeightedExperts_frame

def multiplyLossWeightSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r30_z = tl.arange($(rows))
    r30_value = (tl.load($(input) + $(0), dtype=tl.float32) * 0.01625)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(output) + r30_z, r30_value)
  }

theorem multiplyLossWeight_source :
    original30.surfaceBody = (multiplyLossWeightSource 1 "vsum_5" "vmul_4").surfaceBody := rfl

def multiplyLossWeightRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (multiplyLossWeightSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [multiplyLossWeightSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem multiplyLossWeight_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 1 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (multiplyLossWeightSource rows input output).surfaceBody s := by
  simp [multiplyLossWeightSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 1) inputBound

theorem multiplyLossWeight_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (multiplyLossWeightRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [multiplyLossWeightRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean multiplyLossWeight_source
#axiomsClean multiplyLossWeight_safe
#axiomsClean multiplyLossWeight_frame

def divideForwardLossSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r31_z = tl.arange($(rows))
    r31_value = (tl.load($(input) + $(0), dtype=tl.float32) / 4.0)
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(rows)])
    tl.store($(output) + r31_z, r31_value)
  }

theorem divideForwardLoss_source :
    original31.surfaceBody = (divideForwardLossSource 1 "vmul_4" "vdiv_2").surfaceBody := rfl

def divideForwardLossRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (divideForwardLossSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [divideForwardLossSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem divideForwardLoss_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 1 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (divideForwardLossSource rows input output).surfaceBody s := by
  simp [divideForwardLossSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 1) inputBound

theorem divideForwardLoss_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (divideForwardLossRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [divideForwardLossRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean divideForwardLoss_source
#axiomsClean divideForwardLoss_safe
#axiomsClean divideForwardLoss_frame

def divideBatchConstantSource (rows : Nat) (output : RegionName) : ComputeKernel := triton {
    r32_z = tl.arange($(rows))
    r32_value = (1.0 / 4.0)
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(output) + r32_z, r32_value)
  }

theorem divideBatchConstant_source :
    original32.surfaceBody = (divideBatchConstantSource 1 "vdiv_3").surfaceBody := rfl

def divideBatchConstantRun (rest : Algebra Word) (rows : Nat) (output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (divideBatchConstantSource rows output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [divideBatchConstantSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem divideBatchConstant_safe (rest : Algebra Word) (rows : Nat) (output : RegionName)
    (bounds : RegionName → Nat) 
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (divideBatchConstantSource rows output).surfaceBody s := by
  simp [divideBatchConstantSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound

theorem divideBatchConstant_frame (rest : Algebra Word) (rows : Nat) (output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (divideBatchConstantRun rest rows output s).val.mem r off = s.mem r off := by
  simp only [divideBatchConstantRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean divideBatchConstant_source
#axiomsClean divideBatchConstant_safe
#axiomsClean divideBatchConstant_frame

def originalCoefficientConstantSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r33_z = tl.arange($(rows))
    r33_value = (tl.load($(input) + $(0), dtype=tl.float32) * 0.01625)
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(rows)])
    tl.store($(output) + r33_z, r33_value)
  }

theorem originalCoefficientConstant_source :
    original33.surfaceBody = (originalCoefficientConstantSource 1 "vdiv_3" "vmul_5").surfaceBody := rfl

def originalCoefficientConstantRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalCoefficientConstantSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalCoefficientConstantSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem originalCoefficientConstant_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 1 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalCoefficientConstantSource rows input output).surfaceBody s := by
  simp [originalCoefficientConstantSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 1) inputBound

theorem originalCoefficientConstant_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalCoefficientConstantRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [originalCoefficientConstantRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean originalCoefficientConstant_source
#axiomsClean originalCoefficientConstant_safe
#axiomsClean originalCoefficientConstant_frame

def applyOriginalCoefficientSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r34_z = tl.arange($(rows))
    r34_value = (tl.load($(input) + $(0), dtype=tl.float32) * tl.load($(second) + ((((r34_z / $(16)) % $(4)) * $(16)) + (r34_z % $(16))), dtype=tl.float32))
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(rows)])
    tl.store($(output) + r34_z, r34_value)
  }

theorem applyOriginalCoefficient_source :
    original34.surfaceBody = (applyOriginalCoefficientSource 64 "vmul_5" "vmul_2" "vmul_6").surfaceBody := rfl

def applyOriginalCoefficientRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (applyOriginalCoefficientSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [applyOriginalCoefficientSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem applyOriginalCoefficient_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 1 ≤ bounds input) (secondBound : 64 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (applyOriginalCoefficientSource rows input second output).surfaceBody s := by
  simp [applyOriginalCoefficientSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 1) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 64) secondBound

theorem applyOriginalCoefficient_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (applyOriginalCoefficientRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [applyOriginalCoefficientRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean applyOriginalCoefficient_source
#axiomsClean applyOriginalCoefficient_safe
#axiomsClean applyOriginalCoefficient_frame

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Weights
