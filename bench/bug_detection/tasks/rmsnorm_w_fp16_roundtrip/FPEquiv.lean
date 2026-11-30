import bench.bug_detection.AdmittedKernelPair
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.IO

namespace VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip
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

/-- In Proofs/FP/FixedModel.lean, exact_model_excludes_admission proves that
the exact backend violates ADD-ASSOC when its finite guard contains 2^24 and 1. -/
def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

end
end VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip
