import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_mtp_roll_packed_dx.IO

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
noncomputable section

def runtime (e : AdmittedKernelPair.Model) : AdmittedKernelPair.Runtime where
  Carrier := e.Carrier
  inhabited := inferInstance
  backend := e.algebra
  io := IO.FP.io e.Carrier
  admissible := IO.FP.admissible

def original : AdmittedKernelPair.Program runtime where
  kernel := Kernels.original
  outputPrecision := [.bf16]

def candidate : AdmittedKernelPair.Program runtime where
  kernel := Kernels.candidate
  outputPrecision := [.bf16]

abbrev Rules := FP.ScalarArithmetic.Rules

/-- The fixed-model result in Proofs/FP/FixedModel.lean concerns its chosen
primitive backend. A counterexample here needs a shared interpretation of R
and an admissible input; a proof may use the admitted rewrites. -/
def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx
