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

def epsilon : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue (1 / 100000000000000000000)

private theorem epsilon_literal (rest : Algebra Word) (p : Option ComputeDType) (d : FloatDType) :
    (model rest).literal p d (0.00000000000000000001 : ℝ) = store32 epsilon := by
  simp only [model, withWitnessSigmoid, arithmeticModel, literalModel, epsilon]
  norm_num

def denominatorSource (stem : String) (rows : Nat) (input output : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [rows] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange rows)),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.add NumericDType.real Broadcast.scalarR
            (Op.load TileDType.real (MemAccess.region (Region.cast input) (Op.ref TileDType.nat [rows] (reg stem .rowIndex)))
              MaskOpt.none)
            (Op.const (0.00000000000000000001 : ℝ))))),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.castFloat FloatDType.real FloatDType.real (Op.ref TileDType.real [rows] (reg stem .value))))),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))),
    ComputeStmt.store TileDType.real [rows] (MemAccess.region (Region.cast output) (Op.ref TileDType.nat [rows] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))) MaskOpt.none]

def denominatorRun (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (denominatorSource stem rows input output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [denominatorSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity, epsilon_literal]
  rfl

theorem denominator_safe (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (denominatorSource stem rows input output) s := by
  simp [denominatorSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, reg_eq_iff, numeric, bop, Broadcast.leftIndex,
    Broadcast.rightIndex, Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs,
    load_fp32, cast_real_identity, epsilon_literal]
  exact ⟨fun i => i.isLt.trans_le inputBound, fun i => i.isLt.trans_le outputBound⟩

theorem denominator_frame (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (denominatorRun stem rest rows input output s).val.mem r off = s.mem r off := by
  simp only [denominatorRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem denominator_values (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32) (row : Nat) (inside : row < rows)
    (read : s.mem input row = Cell.mk .real (store32 (values row))) :
    (denominatorRun stem rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (FP.add .ieeeValue (values row) epsilon)) := by
  simp only [denominatorRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows output _ _ row inside]
  dsimp only
  rw [read]
  rfl

def normalizationSource (stem : String) (elements : Nat) (input denominator output : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [elements] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange elements)),
    ComputeStmt.assign TileDType.real [elements] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.div NumericDType.real Broadcast.nil.consSame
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
              (MemAccess.region (Region.cast denominator)
                (Op.mod IntegralDType.nat Broadcast.scalarR
                  (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [elements] (reg stem .rowIndex)) (Op.constNat 16))
                  (Op.constNat 32)))
              MaskOpt.none)))),
    ComputeStmt.assign TileDType.real [elements] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.castFloat FloatDType.real FloatDType.real (Op.ref TileDType.real [elements] (reg stem .value))))),
    ComputeStmt.assign TileDType.real [elements] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.real [elements] (reg stem .value))),
    ComputeStmt.store TileDType.real [elements] (MemAccess.region (Region.cast output) (Op.ref TileDType.nat [elements] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.real [elements] (reg stem .value))) MaskOpt.none]

def normalizationRun (stem : String) (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (normalizationSource stem elements input denominator output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [normalizationSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    ofFloat, toFloat, Region.cast, store, State.scatter_regs, load_fp32, cast_real_identity]
  rfl

theorem normalization_safe (stem : String) (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (denominatorBound : 32 ≤ bounds denominator) (outputBound : elements ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (normalizationSource stem elements input denominator output) s := by
  simp [normalizationSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, reg_eq_iff, numeric, integralFloorDiv, integralMod,
    bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat, Region.cast, store,
    State.scatter_regs, load_fp32, cast_real_identity]
  refine ⟨⟨?_, ?_⟩, fun i => i.isLt.trans_le outputBound⟩
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact (Nat.mod_lt _ (by decide : 0 < 32)).trans_le denominatorBound

theorem normalization_frame (stem : String) (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ elements ≤ off) :
    (normalizationRun stem rest elements input denominator output s).val.mem r off = s.mem r off := by
  simp only [normalizationRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame elements output _ _ r off outside

theorem normalization_values (stem : String) (rest : Algebra Word) (elements : Nat) (input denominator output : RegionName)
    (s : State Word) (fit : elements ≤ 512) (off : Nat) (inside : off < elements)
    (top bottom : FP.Value .fp32)
    (readInput : s.mem input off = Cell.mk .real (store32 top))
    (readDenominator : s.mem denominator (off / 16) = Cell.mk .real (store32 bottom)) :
    (normalizationRun stem rest elements input denominator output s).val.mem output off =
      Cell.mk .real (store32 (FP.div .ieeeValue top bottom)) := by
  simp only [normalizationRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at elements output _ _ off inside]
  dsimp only
  have row : off / 16 % 32 = off / 16 := Nat.mod_eq_of_lt (by omega)
  have index : off / 16 * 16 + off % 16 = off := by omega
  rw [row, index, readInput, readDenominator]
  rfl

#axiomsClean denominatorRun
#axiomsClean denominator_safe
#axiomsClean denominator_frame
#axiomsClean denominator_values
#axiomsClean normalizationRun
#axiomsClean normalization_safe
#axiomsClean normalization_frame
#axiomsClean normalization_values

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages
