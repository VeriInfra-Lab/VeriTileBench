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

def multiplyProbabilitiesByCountsSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r22_z = tl.arange($(rows))
    r22_value = (tl.load($(input) + ((((r22_z / $(16)) % $(4)) * $(16)) + (r22_z % $(16))), dtype=tl.float32) * tl.toReal(tl.load($(second) + ((((r22_z / $(16)) % $(4)) * $(16)) + (r22_z % $(16))), dtype=tl.int64)))
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(output) + r22_z, r22_value)
  }

theorem multiplyProbabilitiesByCounts_source :
    candidate22.surfaceBody = (multiplyProbabilitiesByCountsSource 64 "candidate_vsum_3" "candidate_vsum_2" "candidate_vmul_2").surfaceBody := rfl

def multiplyProbabilitiesByCountsRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (multiplyProbabilitiesByCountsSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [multiplyProbabilitiesByCountsSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem multiplyProbabilitiesByCounts_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 64 ≤ bounds input) (secondBound : 64 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (multiplyProbabilitiesByCountsSource rows input second output).surfaceBody s := by
  simp [multiplyProbabilitiesByCountsSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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
    | exact Nat.lt_of_lt_of_le (by omega : _ < 64) secondBound

theorem multiplyProbabilitiesByCounts_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (multiplyProbabilitiesByCountsRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [multiplyProbabilitiesByCountsRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean multiplyProbabilitiesByCounts_source
#axiomsClean multiplyProbabilitiesByCounts_safe
#axiomsClean multiplyProbabilitiesByCounts_frame

def sumWeightedRowsSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r23_z = tl.arange($(rows))
    r23_lane = tl.arange($(16))
    r23_value = tl.sum(tl.load($(input) + ((r23_z[:, None] * $(16)) + r23_lane[None, :]), dtype=tl.float32), axis=1)
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(output) + r23_z, r23_value)
  }

theorem sumWeightedRows_source :
    candidate23.surfaceBody = (sumWeightedRowsSource 4 "candidate_vmul_2" "candidate_vsum_5").surfaceBody := rfl

def sumWeightedRowsRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (sumWeightedRowsSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [sumWeightedRowsSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity, model, arithmeticModel,
    withWitnessSigmoid, PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem sumWeightedRows_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows * 16 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (sumWeightedRowsSource rows input output).surfaceBody s := by
  simp [sumWeightedRowsSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity, model, arithmeticModel,
    withWitnessSigmoid, PermuteProbabilityPair.model, PermutePair.profile]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < rows * 16) inputBound

theorem sumWeightedRows_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (sumWeightedRowsRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [sumWeightedRowsRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean sumWeightedRows_source
#axiomsClean sumWeightedRows_safe
#axiomsClean sumWeightedRows_frame

def meanForwardLossSource (input output : RegionName) : ComputeKernel := triton {
    r27_z = tl.arange($(1))
    r27_lane = tl.arange($(4))
    r27_value = (tl.sum(tl.load($(input) + r27_lane[None, :], dtype=tl.float32), axis=1) / 4.0)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(1)])
    tl.store($(output) + r27_z, r27_value)
  }

theorem meanForwardLoss_source :
    candidate27.surfaceBody = (meanForwardLossSource "candidate_vdiv_1" "candidate_vmean").surfaceBody := rfl

def meanForwardLossRun (rest : Algebra Word) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (meanForwardLossSource input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [meanForwardLossSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity, model, arithmeticModel,
    withWitnessSigmoid, PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem meanForwardLoss_safe (rest : Algebra Word) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 4 ≤ bounds input)
    (outputBound : 1 ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (meanForwardLossSource input output).surfaceBody s := by
  simp [meanForwardLossSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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
    | exact Nat.lt_of_lt_of_le (by omega : _ < 4) inputBound

theorem meanForwardLoss_frame (rest : Algebra Word) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ 1 ≤ off) :
    (meanForwardLossRun rest input output s).val.mem r off = s.mem r off := by
  simp only [meanForwardLossRun]
  rw [show TileShape.allIndices [1] = [(⟨0, by decide⟩, PUnit.unit)] by decide +kernel]
  simp only [List.foldl_cons, List.foldl_nil]
  apply State.write_other
  exact outside.elim Or.inl (fun h => Or.inr (by omega))

#axiomsClean meanForwardLoss_source
#axiomsClean meanForwardLoss_safe
#axiomsClean meanForwardLoss_frame

def weightForwardLossSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r28_z = tl.arange($(rows))
    r28_value = (tl.load($(input) + $(0), dtype=tl.float32) * 2.08)
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(rows)])
    tl.store($(output) + r28_z, r28_value)
  }

theorem weightForwardLoss_source :
    candidate28.surfaceBody = (weightForwardLossSource 1 "candidate_vmean" "candidate_vmul_4").surfaceBody := rfl

def weightForwardLossRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (weightForwardLossSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [weightForwardLossSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem weightForwardLoss_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 1 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (weightForwardLossSource rows input output).surfaceBody s := by
  simp [weightForwardLossSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem weightForwardLoss_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (weightForwardLossRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [weightForwardLossRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean weightForwardLoss_source
#axiomsClean weightForwardLoss_safe
#axiomsClean weightForwardLoss_frame

def candidateCoefficientConstantSource (rows : Nat) (output : RegionName) : ComputeKernel := triton {
    r29_z = tl.arange($(rows))
    r29_value = (1.0 * 2.08)
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(rows)])
    tl.store($(output) + r29_z, r29_value)
  }

theorem candidateCoefficientConstant_source :
    candidate29.surfaceBody = (candidateCoefficientConstantSource 1 "candidate_vmul_5").surfaceBody := rfl

def candidateCoefficientConstantRun (rest : Algebra Word) (rows : Nat) (output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateCoefficientConstantSource rows output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateCoefficientConstantSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem candidateCoefficientConstant_safe (rest : Algebra Word) (rows : Nat) (output : RegionName)
    (bounds : RegionName → Nat) 
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateCoefficientConstantSource rows output).surfaceBody s := by
  simp [candidateCoefficientConstantSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound

theorem candidateCoefficientConstant_frame (rest : Algebra Word) (rows : Nat) (output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateCoefficientConstantRun rest rows output s).val.mem r off = s.mem r off := by
  simp only [candidateCoefficientConstantRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean candidateCoefficientConstant_source
#axiomsClean candidateCoefficientConstant_safe
#axiomsClean candidateCoefficientConstant_frame

def divideCandidateCoefficientSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r30_z = tl.arange($(rows))
    r30_value = (tl.load($(input) + $(0), dtype=tl.float32) / 4.0)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(rows)])
    tl.store($(output) + r30_z, r30_value)
  }

theorem divideCandidateCoefficient_source :
    candidate30.surfaceBody = (divideCandidateCoefficientSource 4 "candidate_vmul_5" "candidate_vdiv_2").surfaceBody := rfl

def divideCandidateCoefficientRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (divideCandidateCoefficientSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [divideCandidateCoefficientSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem divideCandidateCoefficient_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 1 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (divideCandidateCoefficientSource rows input output).surfaceBody s := by
  simp [divideCandidateCoefficientSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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

theorem divideCandidateCoefficient_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (divideCandidateCoefficientRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [divideCandidateCoefficientRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean divideCandidateCoefficient_source
#axiomsClean divideCandidateCoefficient_safe
#axiomsClean divideCandidateCoefficient_frame

def scaleCandidateCoefficientSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r31_z = tl.arange($(rows))
    r31_value = (tl.load($(input) + r31_z, dtype=tl.float32) / tl.toReal(tl.load($(second) + r31_z, dtype=tl.int64)))
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(rows)])
    tl.store($(output) + r31_z, r31_value)
  }

theorem scaleCandidateCoefficient_source :
    candidate31.surfaceBody = (scaleCandidateCoefficientSource 4 "candidate_vdiv_2" "candidate_vmul_3" "candidate_vdiv_3").surfaceBody := rfl

def scaleCandidateCoefficientRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (scaleCandidateCoefficientSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [scaleCandidateCoefficientSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem scaleCandidateCoefficient_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input) (secondBound : rows ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (scaleCandidateCoefficientSource rows input second output).surfaceBody s := by
  simp [scaleCandidateCoefficientSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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
    | exact i.isLt.trans_le secondBound

theorem scaleCandidateCoefficient_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (scaleCandidateCoefficientRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [scaleCandidateCoefficientRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean scaleCandidateCoefficient_source
#axiomsClean scaleCandidateCoefficient_safe
#axiomsClean scaleCandidateCoefficient_frame

def applyCandidateCoefficientSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r32_z = tl.arange($(rows))
    r32_value = (tl.load($(input) + ((r32_z / $(16)) % $(4)), dtype=tl.float32) * tl.toReal(tl.load($(second) + ((((r32_z / $(16)) % $(4)) * $(16)) + (r32_z % $(16))), dtype=tl.int64)))
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(rows)])
    tl.store($(output) + r32_z, r32_value)
  }

theorem applyCandidateCoefficient_source :
    candidate32.surfaceBody = (applyCandidateCoefficientSource 64 "candidate_vdiv_3" "candidate_vsum_2" "candidate_vmul_6").surfaceBody := rfl

def applyCandidateCoefficientRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (applyCandidateCoefficientSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [applyCandidateCoefficientSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem applyCandidateCoefficient_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 4 ≤ bounds input) (secondBound : 64 ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (applyCandidateCoefficientSource rows input second output).surfaceBody s := by
  simp [applyCandidateCoefficientSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    try intro lane
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 4) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 64) secondBound

theorem applyCandidateCoefficient_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (applyCandidateCoefficientRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [applyCandidateCoefficientRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean applyCandidateCoefficient_source
#axiomsClean applyCandidateCoefficient_safe
#axiomsClean applyCandidateCoefficient_frame

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Weights
