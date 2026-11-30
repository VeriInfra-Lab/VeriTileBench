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

def nanSource (stem : String) (count : Nat) (output : RegionName) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [count] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange count)),
    ComputeStmt.assign TileDType.real [] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.bitcast ComputeDType.uint32 ComputeDType.fp32
          (by decide)
          (ComputeOp.alg ComputeDType.uint32
            (Op.mod IntegralDType.nat Broadcast.nil (Op.constNat 2143289344) (Op.full [] (Op.constNat 4294967296)))))),
    ComputeStmt.store TileDType.real [count] (MemAccess.region (Region.cast output) (Op.ref TileDType.nat [count] (reg stem .rowIndex)))
      (ComputeExpr.alg ((Op.ref TileDType.real [] (reg stem .value)).broadcast [count])) MaskOpt.none]

def nanRun (stem : String) (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (nanSource stem count output) s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [nanSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, reg_eq_iff, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, integralMod,
    ofFloat, toFloat, Region.cast, store, State.scatter_regs]
  rfl

theorem nan_safe (stem : String) (rest : Algebra Word) (count : Nat) (output : RegionName)
    (bounds : RegionName → Nat) (outputBound : count ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (nanSource stem count output) s := by
  simp [nanSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, reg_eq_iff, numeric,
    integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs]
  intro i
  exact i.isLt.trans_le outputBound

theorem nan_frame (stem : String) (rest : Algebra Word) (count : Nat) (output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ count ≤ off) :
    (nanRun stem rest count output s).val.mem r off = s.mem r off := by
  simp only [nanRun]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame count output _ _ r off outside

#axiomsClean nanRun
#axiomsClean nan_safe
#axiomsClean nan_frame

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.NumericStages
