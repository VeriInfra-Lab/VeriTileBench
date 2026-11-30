import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Scale

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def toBinary64Source (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r19_z = tl.arange($(rows))
    r19_value = tl.toReal(tl.load($(input) + r19_z, dtype=tl.int64))
    r19_value = r19_value.to(tl.float64)
    r19_value = tl.broadcast_to(r19_value, [$(rows)])
    tl.store($(output) + r19_z, r19_value)
  }

theorem toBinary64_source :
    original19.surfaceBody = (toBinary64Source 4 "vsum_3" "vto_copy_3").surfaceBody := rfl

def toBinary64Run (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (toBinary64Source rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [toBinary64Source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem toBinary64_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (toBinary64Source rows input output).surfaceBody s := by
  simp [toBinary64Source, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem toBinary64_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (toBinary64Run rest rows input output s).val.mem r off = s.mem r off := by
  simp only [toBinary64Run]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean toBinary64_source
#axiomsClean toBinary64_safe
#axiomsClean toBinary64_frame

def halveCountSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(input) + r20_z, dtype=tl.float64) / tl.cast(2.0, tl.float64))
    r20_value = r20_value.to(tl.float64)
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(output) + r20_z, r20_value)
  }

theorem halveCount_source :
    original20.surfaceBody = (halveCountSource 4 "vto_copy_3" "vdiv_1").surfaceBody := rfl

def halveCountRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (halveCountSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [halveCountSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem halveCount_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (halveCountSource rows input output).surfaceBody s := by
  simp [halveCountSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem halveCount_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (halveCountRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [halveCountRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean halveCount_source
#axiomsClean halveCount_safe
#axiomsClean halveCount_frame

def clampCountSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.maximum(tl.load($(input) + r21_z, dtype=tl.float64), tl.cast(1.0, tl.float64))
    r21_value = r21_value.to(tl.float64)
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(output) + r21_z, r21_value)
  }

theorem clampCount_source :
    original21.surfaceBody = (clampCountSource 4 "vdiv_1" "vclamp_min").surfaceBody := rfl

def clampCountRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (clampCountSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [clampCountSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem clampCount_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (clampCountSource rows input output).surfaceBody s := by
  simp [clampCountSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem clampCount_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (clampCountRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [clampCountRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean clampCount_source
#axiomsClean clampCount_safe
#axiomsClean clampCount_frame

def reciprocalSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r22_z = tl.arange($(rows))
    r22_value = 1.0 / tl.load($(input) + r22_z, dtype=tl.float64)
    r22_value = r22_value.to(tl.float64)
    r22_value = tl.broadcast_to(r22_value, [$(rows)])
    tl.store($(output) + r22_z, r22_value)
  }

theorem reciprocal_source :
    original22.surfaceBody = (reciprocalSource 4 "vclamp_min" "vreciprocal").surfaceBody := rfl

def reciprocalRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (reciprocalSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [reciprocalSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem reciprocal_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (reciprocalSource rows input output).surfaceBody s := by
  simp [reciprocalSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem reciprocal_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (reciprocalRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [reciprocalRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean reciprocal_source
#axiomsClean reciprocal_safe
#axiomsClean reciprocal_frame

def scaleReciprocalSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r23_z = tl.arange($(rows))
    r23_value = (tl.load($(input) + r23_z, dtype=tl.float64) * tl.cast(8.0, tl.float64))
    r23_value = r23_value.to(tl.float64)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(output) + r23_z, r23_value)
  }

theorem scaleReciprocal_source :
    original23.surfaceBody = (scaleReciprocalSource 4 "vreciprocal" "vmul_1").surfaceBody := rfl

def scaleReciprocalRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (scaleReciprocalSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [scaleReciprocalSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem scaleReciprocal_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (scaleReciprocalSource rows input output).surfaceBody s := by
  simp [scaleReciprocalSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem scaleReciprocal_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (scaleReciprocalRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [scaleReciprocalRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean scaleReciprocal_source
#axiomsClean scaleReciprocal_safe
#axiomsClean scaleReciprocal_frame

def squareReciprocalSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r24_z = tl.arange($(rows))
    r24_value = ((tl.load($(input) + r24_z, dtype=tl.float64)) * (tl.load($(input) + r24_z, dtype=tl.float64)))
    r24_value = r24_value.to(tl.float64)
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(output) + r24_z, r24_value)
  }

theorem squareReciprocal_source :
    original24.surfaceBody = (squareReciprocalSource 4 "vmul_1" "vpow_1").surfaceBody := rfl

def squareReciprocalRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (squareReciprocalSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [squareReciprocalSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem squareReciprocal_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (squareReciprocalSource rows input output).surfaceBody s := by
  simp [squareReciprocalSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem squareReciprocal_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (squareReciprocalRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [squareReciprocalRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean squareReciprocal_source
#axiomsClean squareReciprocal_safe
#axiomsClean squareReciprocal_frame

def narrowScaleSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r25_z = tl.arange($(rows))
    r25_value = tl.load($(input) + r25_z, dtype=tl.float64)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(output) + r25_z, r25_value)
  }

theorem narrowScale_source :
    original25.surfaceBody = (narrowScaleSource 4 "vpow_1" "vto_copy_4").surfaceBody := rfl

def narrowScaleRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (narrowScaleSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [narrowScaleSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem narrowScale_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (narrowScaleSource rows input output).surfaceBody s := by
  simp [narrowScaleSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem narrowScale_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (narrowScaleRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [narrowScaleRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean narrowScale_source
#axiomsClean narrowScale_safe
#axiomsClean narrowScale_frame

def halveIntegerSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r20_z = tl.arange($(rows))
    r20_value = (tl.load($(input) + r20_z, dtype=tl.int64) / tl.full([], $(2), dtype=tl.int64))
    r20_value = tl.broadcast_to(r20_value, [$(rows)])
    tl.store($(output) + r20_z, r20_value)
  }

theorem halveInteger_source :
    candidate20.surfaceBody = (halveIntegerSource 4 "candidate_vsum_4" "candidate_vfloor_divide").surfaceBody := rfl

def halveIntegerRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (halveIntegerSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [halveIntegerSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem halveInteger_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (halveIntegerSource rows input output).surfaceBody s := by
  simp [halveIntegerSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem halveInteger_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (halveIntegerRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [halveIntegerRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean halveInteger_source
#axiomsClean halveInteger_safe
#axiomsClean halveInteger_frame

def clampIntegerSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r21_z = tl.arange($(rows))
    r21_value = tl.maximum(tl.load($(input) + r21_z, dtype=tl.int64), tl.full([], $(1), dtype=tl.int64))
    r21_value = tl.broadcast_to(r21_value, [$(rows)])
    tl.store($(output) + r21_z, r21_value)
  }

theorem clampInteger_source :
    candidate21.surfaceBody = (clampIntegerSource 4 "candidate_vfloor_divide" "candidate_vclamp_min").surfaceBody := rfl

def clampIntegerRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (clampIntegerSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [clampIntegerSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold, numericLt,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem clampInteger_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (clampIntegerSource rows input output).surfaceBody s := by
  simp [clampIntegerSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, numericLt,
    integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem clampInteger_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (clampIntegerRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [clampIntegerRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean clampInteger_source
#axiomsClean clampInteger_safe
#axiomsClean clampInteger_frame

def squareIntegerSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r24_z = tl.arange($(rows))
    r24_value = ((tl.load($(input) + r24_z, dtype=tl.int64)) * (tl.load($(input) + r24_z, dtype=tl.int64)))
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(output) + r24_z, r24_value)
  }

theorem squareInteger_source :
    candidate24.surfaceBody = (squareIntegerSource 4 "candidate_vclamp_min" "candidate_vpow_1").surfaceBody := rfl

def squareIntegerRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (squareIntegerSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [squareIntegerSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem squareInteger_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (squareIntegerSource rows input output).surfaceBody s := by
  simp [squareIntegerSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem squareInteger_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (squareIntegerRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [squareIntegerRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean squareInteger_source
#axiomsClean squareInteger_safe
#axiomsClean squareInteger_frame

def doubleIntegerSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r25_z = tl.arange($(rows))
    r25_value = (tl.load($(input) + r25_z, dtype=tl.int64) * tl.full([], $(2), dtype=tl.int64))
    r25_value = tl.broadcast_to(r25_value, [$(rows)])
    tl.store($(output) + r25_z, r25_value)
  }

theorem doubleInteger_source :
    candidate25.surfaceBody = (doubleIntegerSource 4 "candidate_vpow_1" "candidate_vmul_3").surfaceBody := rfl

def doubleIntegerRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (doubleIntegerSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [doubleIntegerSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem doubleInteger_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (doubleIntegerSource rows input output).surfaceBody s := by
  simp [doubleIntegerSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem doubleInteger_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (doubleIntegerRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [doubleIntegerRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean doubleInteger_source
#axiomsClean doubleInteger_safe
#axiomsClean doubleInteger_frame

def normalizeSequenceSource (rows : Nat) (input second output : RegionName) : ComputeKernel := triton {
    r26_z = tl.arange($(rows))
    r26_value = (tl.load($(input) + r26_z, dtype=tl.float32) / tl.toReal(tl.load($(second) + r26_z, dtype=tl.int64)))
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(rows)])
    tl.store($(output) + r26_z, r26_value)
  }

theorem normalizeSequence_source :
    candidate26.surfaceBody = (normalizeSequenceSource 4 "candidate_vsum_5" "candidate_vmul_3" "candidate_vdiv_1").surfaceBody := rfl

def normalizeSequenceRun (rest : Algebra Word) (rows : Nat) (input second output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (normalizeSequenceSource rows input second output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [normalizeSequenceSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem normalizeSequence_safe (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input) (secondBound : rows ≤ bounds second)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (normalizeSequenceSource rows input second output).surfaceBody s := by
  simp [normalizeSequenceSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  exact ⟨⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le secondBound⟩,
    fun i => i.isLt.trans_le outputBound⟩

theorem normalizeSequence_frame (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (normalizeSequenceRun rest rows input second output s).val.mem r off = s.mem r off := by
  simp only [normalizeSequenceRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

#axiomsClean normalizeSequence_source
#axiomsClean normalizeSequence_safe
#axiomsClean normalizeSequence_frame

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Scale
