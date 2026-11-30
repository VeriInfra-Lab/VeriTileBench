import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SigmoidInput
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

def castSource (stem : String) (rows : Nat) (destination : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [rows] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange rows)),
    ComputeStmt.assign TileDType.bf16 [rows] (reg stem .value)
      (ComputeExpr.alg
        (Op.load TileDType.bf16
          (MemAccess.region (Region.cast ("input0" : RegionName))
            (Op.add NumericDType.nat Broadcast.nil.consSame
              (Op.mul NumericDType.nat Broadcast.scalarR
                (Op.mod IntegralDType.nat Broadcast.scalarR
                  (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [rows] (reg stem .rowIndex)) (Op.constNat 16))
                  (Op.constNat 32))
                (Op.constNat 16))
              (Op.mod IntegralDType.nat Broadcast.scalarR (Op.ref TileDType.nat [rows] (reg stem .rowIndex)) (Op.constNat 16))))
          MaskOpt.none)),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.castFloat FloatDType.bf16 FloatDType.real (Op.ref TileDType.bf16 [rows] (reg stem .value))))),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))),
    ComputeStmt.store TileDType.real [rows] (MemAccess.region (Region.cast destination) (Op.ref TileDType.nat [rows] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))) MaskOpt.none]

def castRun (stem : String) (rest : Algebra Word) (rows : Nat) (destination : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (castSource stem rows destination) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [castSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem cast_run_safe (stem : String) (rest : Algebra Word) (rows : Nat) (destination : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds "input0")
    (outputBound : rows ≤ bounds destination) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (castSource stem rows destination) s := by
  simp [castSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    change i.val / 16 % 32 * 16 + i.val % 16 < 512
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem cast_frame (stem : String) (rest : Algebra Word) (rows : Nat) (destination : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ destination ∨ rows ≤ off) :
    (castRun stem rest rows destination s).val.mem r off = s.mem r off := by
  simp only [castRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows destination _ _ r off outside

theorem cast_values (stem : String) (rest : Algebra Word) (rows : Nat) (destination : RegionName) (s : State Word)
    (fit : rows ≤ 512)
    (raw : ∀ i < 512, s.mem "input0" i = Cell.mk .bf16 (store16 (logitsWord i)))
    (i : Nat) (inside : i < rows) :
    (castRun stem rest rows destination s).val.mem destination i =
      Cell.mk .real (store32 (FP.cast .fp32 .ieeeValue (logitsWord i))) := by
  simp only [castRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows destination _ _ i inside]
  dsimp only
  have index : i / 16 % 32 * 16 + i % 16 = i := by
    rw [Nat.mod_eq_of_lt (show i / 16 < 32 by omega)]
    omega
  rw [index, raw i (inside.trans_le fit)]
  rfl

#axiomsClean castRun
#axiomsClean cast_run_safe
#axiomsClean cast_values
#axiomsClean cast_frame

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages
