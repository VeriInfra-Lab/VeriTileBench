import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.NaNStages
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortRegisters
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward
open VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution (reg reg_eq_iff)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

private theorem compare_words (rest : Algebra Word) (p : Option ComputeDType) (d : FloatDType) :
    (model rest).compareEq p d = some (fun a b => FP.eq .ieeeValue a.f32 b.f32) := rfl

def isNaNSource (stem : String) (elements : Nat) (input output : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [elements] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange elements)),
    ComputeStmt.assign TileDType.bool [elements] (reg stem .value)
      (ComputeExpr.alg
        (Op.ne ComparableDType.real Broadcast.nil.consSame
          (Op.load TileDType.real
            (MemAccess.region (Region.cast input)
              (Op.add NumericDType.nat Broadcast.nil.consSame
                (Op.mul NumericDType.nat Broadcast.scalarR
                  (Op.mod IntegralDType.nat Broadcast.scalarR
                    (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))
                    (Op.constNat 32))
                  (Op.constNat 16))
                (Op.mod IntegralDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))))
            MaskOpt.none)
          (Op.load TileDType.real
            (MemAccess.region (Region.cast input)
              (Op.add NumericDType.nat Broadcast.nil.consSame
                (Op.mul NumericDType.nat Broadcast.scalarR
                  (Op.mod IntegralDType.nat Broadcast.scalarR
                    (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))
                    (Op.constNat 32))
                  (Op.constNat 16))
                (Op.mod IntegralDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))))
            MaskOpt.none))),
    ComputeStmt.assign TileDType.bool [elements] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.bool [elements] (reg stem .value))),
    ComputeStmt.store TileDType.bool [elements] (MemAccess.region (Region.cast output) (Op.ref TileDType.nat [elements] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.bool [elements] (reg stem .value))) MaskOpt.none]

def isNaNRun (stem : String) (rest : Algebra Word) (elements : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (isNaNSource stem elements input output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [isNaNSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, numericEq, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, compare_words]
  rfl

theorem isnan_safe (stem : String) (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (isNaNSource stem elements input output) s := by
  simp [isNaNSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, reg_eq_iff, numeric, numericEq,
    integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, load_fp32, compare_words]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem isnan_frame (stem : String) (rest : Algebra Word) (elements : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (isNaNRun stem rest elements input output s).val.mem r off = s.mem r off := by
  simp only [isNaNRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame elements output _ _ r off outside

private theorem row_address (off : Nat) (inside : off < 512) :
    off / 16 % 32 * 16 + off % 16 = off := by
  rw [Nat.mod_eq_of_lt (show off / 16 < 32 by omega)]
  omega

theorem isnan_values (stem : String) (rest : Algebra Word) (elements : Nat) (input output : RegionName) (s : State Word)
    (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (value : FP.Value .fp32) (read : s.mem input off = Cell.mk .real (store32 value)) :
    (isNaNRun stem rest elements input output s).val.mem output off =
      Cell.mk .bool (!(FP.eq .ieeeValue value value)) := by
  simp only [isNaNRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  rw [row_address off (inside.trans_le fit), read]
  rfl

def filterSource (stem : String) (elements : Nat) (nan input flags output : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [elements] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange elements)),
    ComputeStmt.assign TileDType.real [elements] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          ((Op.load TileDType.bool
                (MemAccess.region (Region.cast flags)
                  (Op.add NumericDType.nat Broadcast.nil.consSame
                    (Op.mul NumericDType.nat Broadcast.scalarR
                      (Op.mod IntegralDType.nat Broadcast.scalarR
                        (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))
                        (Op.constNat 32))
                      (Op.constNat 16))
                    (Op.mod IntegralDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))))
                MaskOpt.none).where
            ((Op.load TileDType.real (MemAccess.region (Region.cast nan) (Op.constNat 0)) MaskOpt.none).broadcast
              [elements])
            (Op.load TileDType.real
              (MemAccess.region (Region.cast input)
                (Op.add NumericDType.nat Broadcast.nil.consSame
                  (Op.mul NumericDType.nat Broadcast.scalarR
                    (Op.mod IntegralDType.nat Broadcast.scalarR
                      (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))
                      (Op.constNat 32))
                    (Op.constNat 16))
                  (Op.mod IntegralDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))))
              MaskOpt.none)))),
    ComputeStmt.assign TileDType.real [elements] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.castFloat FloatDType.real FloatDType.real (Op.ref TileDType.real [elements] (reg stem .value))))),
    ComputeStmt.assign TileDType.real [elements] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.real [elements] (reg stem .value))),
    ComputeStmt.store TileDType.real [elements] (MemAccess.region (Region.cast output) (Op.ref TileDType.nat [elements] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.real [elements] (reg stem .value))) MaskOpt.none]

def filterRun (stem : String) (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (filterSource stem elements nan input flags output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [filterSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem filter_safe (stem : String) (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName)
    (bounds : RegionName → Nat) (nanBound : 1 ≤ bounds nan) (inputBound : 512 ≤ bounds input)
    (flagBound : 512 ≤ bounds flags) (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (filterSource stem elements nan input flags output) s := by
  simp [filterSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, reg_eq_iff, numeric,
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

theorem filter_frame (stem : String) (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (filterRun stem rest elements nan input flags output s).val.mem r off = s.mem r off := by
  simp only [filterRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame elements output _ _ r off outside

theorem filter_finite (stem : String) (rest : Algebra Word) (elements : Nat) (nan input flags output : RegionName)
    (s : State Word) (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (word : FP.Value .fp32) (raw : s.mem input off = Cell.mk .real (store32 word))
    (flag : s.mem flags off = Cell.mk .bool Bool.false) :
    (filterRun stem rest elements nan input flags output s).val.mem output off = Cell.mk .real (store32 word) := by
  simp only [filterRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  simp only [row_address off (inside.trans_le fit), raw, flag, ComputeDType.eraseDType,
    Cell.read_same, Bool.false_eq_true, if_false]

#axiomsClean isNaNRun
#axiomsClean isnan_safe
#axiomsClean isnan_frame
#axiomsClean isnan_values
#axiomsClean filterRun
#axiomsClean filter_safe
#axiomsClean filter_frame
#axiomsClean filter_finite

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages
