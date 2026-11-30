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

open CounterexampleWords (sigmoid sigmoidBits logitWord sigmoid_certificate)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (sigmoidTable table_lookup)

def logitsWord (off : Nat) : FP.Value .bf16 :=
  FP.Value.ofBits .bf16 (logitWord (off / 16) (off % 16))

def witnessSigmoid (off : Nat) : FP.Value .fp32 := sigmoid (off / 16) (off % 16)

theorem witness_sigmoid_eval (rest : Algebra Word) (precision : Option ComputeDType) (off : Nat) :
    (withWitnessSigmoid rest).unary precision .sigmoid
      (store32 (FP.cast .fp32 .ieeeValue (logitsWord off))) = store32 (witnessSigmoid off) := by
  have widened :
      (FP.cast .fp32 .ieeeValue (logitsWord off)).bits.toNat =
        logitWord (off / 16) (off % 16) * 65536 := by
    unfold logitsWord logitWord
    split_ifs <;> decide +kernel
  have lookup := table_lookup _ _ (sigmoid_certificate (off / 16) (off % 16))
  change (match sigmoidTable.lookup (FP.cast .fp32 .ieeeValue (logitsWord off)).bits.toNat with
    | some word => store32 (FP.Value.ofBits .fp32 word)
    | none => _) = store32 (witnessSigmoid off)
  rw [widened, lookup]
  rfl

#axiomsClean witness_sigmoid_eval

def sigmoidSource (stem : String) (rows : Nat) (input output : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [rows] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange rows)),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.load TileDType.real
              (MemAccess.region (Region.cast input)
                (Op.add NumericDType.nat Broadcast.nil.consSame
                  (Op.mul NumericDType.nat Broadcast.scalarR
                    (Op.mod IntegralDType.nat Broadcast.scalarR
                      (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [rows] (reg stem .rowIndex)) (Op.constNat 16))
                      (Op.constNat 32))
                    (Op.constNat 16))
                  (Op.mod IntegralDType.nat Broadcast.scalarR (Op.ref TileDType.nat [rows] (reg stem .rowIndex)) (Op.constNat 16))))
              MaskOpt.none).sigmoid)),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.castFloat FloatDType.real FloatDType.real (Op.ref TileDType.real [rows] (reg stem .value))))),
    ComputeStmt.assign TileDType.real [rows] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))),
    ComputeStmt.store TileDType.real [rows] (MemAccess.region (Region.cast output) (Op.ref TileDType.nat [rows] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.real [rows] (reg stem .value))) MaskOpt.none]

def sigmoidRun (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (withWitnessSigmoid rest) (sigmoidSource stem rows input output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [sigmoidSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem sigmoid_run_safe (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input) (outputBound : rows ≤ bounds output)
    (s : State Word) :
    Safety.traceSafeList (withWitnessSigmoid rest) bounds (sigmoidSource stem rows input output) s := by
  simp [sigmoidSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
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

theorem sigmoid_frame (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (sigmoidRun stem rest rows input output s).val.mem r off = s.mem r off := by
  simp only [sigmoidRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem sigmoid_values (stem : String) (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fit : rows ≤ 512)
    (load : ∀ value, rest.fp32Load value = value)
    (cast : ∀ p value, rest.cast p .real .real value = value)
    (sigmoidInput : ∀ i < 512, s.mem input i =
      Cell.mk .real (store32 (FP.cast .fp32 .ieeeValue (logitsWord i))))
    (i : Nat) (inside : i < rows) :
    (sigmoidRun stem rest rows input output s).val.mem output i =
      Cell.mk .real (store32 (witnessSigmoid i)) := by
  simp only [sigmoidRun]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  have index : i / 16 % 32 * 16 + i % 16 = i := by
    rw [Nat.mod_eq_of_lt (show i / 16 < 32 by omega)]
    omega
  rw [index, sigmoidInput i (inside.trans_le fit)]
  have narrowed (p : Option ComputeDType) (value : Word) :
      (withWitnessSigmoid rest).cast p .real .real value = value := cast p value
  have loaded (value : Word) :
      (withWitnessSigmoid rest).fp32Load value = value := load value
  simp only [Cell.read_same, narrowed, loaded, witness_sigmoid_eval]

#axiomsClean sigmoidRun
#axiomsClean sigmoid_run_safe
#axiomsClean sigmoid_frame
#axiomsClean sigmoid_values

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages
