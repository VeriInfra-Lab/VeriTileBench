import bench.bug_detection.tasks.rope_theta_mismatch.Proofs.FP.AngleModel
import bench.bug_detection.tasks.rope__sq16.Proofs.FP.Execution
import bench.support.FP.DenseTile
import bench.support.FP.SiluExpansion

namespace VeriTile.Triton.FP.RotaryAngle
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RotaryPair (Carrier)
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def execution (M : Algebra Carrier) (v : Variant) (rows sequence : Nat) (s : State Carrier) :
    {t : State Carrier // run M (source v rows sequence).surfaceBody s = some t} := by
  cases v
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [source, RotaryPair.referenceBody, newThetaBody, narrowFrequencyBody, halfAngleBody,
      ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg,
      numericEq, numericLt, natLt, integralMod, integralFloorDiv, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs]
    rfl

#axiomsClean execution
end
end VeriTile.Triton.FP.RotaryAngle
