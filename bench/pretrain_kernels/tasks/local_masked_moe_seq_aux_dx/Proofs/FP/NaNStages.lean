import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

private theorem compare_words (rest : Algebra Word) (p : Option ComputeDType) (d : FloatDType) :
    (model rest).compareEq p d = some (fun a b => FP.eq .ieeeValue a.f32 b.f32) := rfl

def isNaNSource (elements : Nat) (input output : RegionName) : ComputeKernel := triton {
  r7_z = tl.arange($(elements))
  r7_value = (tl.load($(input) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32) != tl.load($(input) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32))
  r7_value = tl.broadcast_to(r7_value, [$(elements)])
  tl.store($(output) + r7_z, r7_value)
}

theorem original_isnan_source :
    original7.surfaceBody = (isNaNSource 512 "vdiv" "visnan").surfaceBody := rfl

theorem candidate_isnan_source :
    candidate7.surfaceBody = (isNaNSource 512 "candidate_vdiv" "candidate_visnan").surfaceBody := rfl

def isNaNRun (rest : Algebra Word) (elements : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (isNaNSource elements input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [isNaNSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, compare_words]
  rfl

theorem isnan_safe (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (isNaNSource elements input output).surfaceBody s := by
  simp [isNaNSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, numericEq,
    integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, load_fp32, compare_words]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem isnan_frame (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (isNaNRun rest elements input output s).val.mem r off = s.mem r off := by
  simp only [isNaNRun]
  exact DenseRoundtrip.dense_frame elements output _ _ r off outside

private theorem row_address (off : Nat) (inside : off < 512) :
    off / 16 % 32 * 16 + off % 16 = off := by
  rw [Nat.mod_eq_of_lt (show off / 16 < 32 by omega)]
  omega

theorem isnan_values (rest : Algebra Word) (elements : Nat) (input output : RegionName) (s : State Word)
    (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (value : FP.Value .fp32) (read : s.mem input off = Cell.mk .real (store32 value)) :
    (isNaNRun rest elements input output s).val.mem output off =
      Cell.mk .bool (!(FP.eq .ieeeValue value value)) := by
  simp only [isNaNRun]
  rw [PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  rw [row_address off (inside.trans_le fit), read]
  rfl

def filterSource (elements : Nat) (nan input flags output : RegionName) : ComputeKernel := triton {
  r8_z = tl.arange($(elements))
  r8_value = tl.where(tl.load($(flags) + ((((r8_z / $(16)) % $(32)) * $(16)) + (r8_z % $(16))), dtype=tl.int1), tl.load($(nan) + $(0), dtype=tl.float32), tl.load($(input) + ((((r8_z / $(16)) % $(32)) * $(16)) + (r8_z % $(16))), dtype=tl.float32))
  r8_value = r8_value.to(tl.float32)
  r8_value = tl.broadcast_to(r8_value, [$(elements)])
  tl.store($(output) + r8_z, r8_value)
}

theorem original_filter_source :
    original8.surfaceBody = (filterSource 512 "literal_nan" "vdiv" "visnan" "vwhere").surfaceBody := rfl

theorem candidate_filter_source :
    candidate8.surfaceBody =
      (filterSource 512 "candidate_literal_nan" "candidate_vdiv" "candidate_visnan" "candidate_vwhere").surfaceBody := rfl

def filterRun (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (filterSource elements nan input flags output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [filterSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem filter_safe (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName)
    (bounds : RegionName → Nat) (nanBound : 1 ≤ bounds nan) (inputBound : 512 ≤ bounds input)
    (flagBound : 512 ≤ bounds flags) (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (filterSource elements nan input flags output).surfaceBody s := by
  simp [filterSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric,
    integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le outputBound
    | exact Nat.lt_of_lt_of_le (by decide : 0 < 1) nanBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) inputBound
    | exact Nat.lt_of_lt_of_le (by omega : _ < 512) flagBound

theorem filter_frame (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (filterRun rest elements nan input flags output s).val.mem r off = s.mem r off := by
  simp only [filterRun]
  exact DenseRoundtrip.dense_frame elements output _ _ r off outside

theorem filter_finite (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName)
    (s : State Word) (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (word : FP.Value .fp32) (raw : s.mem input off = Cell.mk .real (store32 word))
    (flag : s.mem flags off = Cell.mk .bool Bool.false) :
    (filterRun rest elements nan input flags output s).val.mem output off = Cell.mk .real (store32 word) := by
  simp only [filterRun]
  rw [PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  simp only [row_address off (inside.trans_le fit), raw, flag, ComputeDType.eraseDType,
    Cell.read_same, Bool.false_eq_true, if_false]

#axiomsClean original_isnan_source
#axiomsClean candidate_isnan_source
#axiomsClean isnan_safe
#axiomsClean isnan_frame
#axiomsClean isnan_values
#axiomsClean original_filter_source
#axiomsClean candidate_filter_source
#axiomsClean filter_safe
#axiomsClean filter_frame
#axiomsClean filter_finite

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward
