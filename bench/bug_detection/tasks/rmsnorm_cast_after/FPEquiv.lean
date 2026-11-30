import bench.bug_detection.AdmittedKernelPair
import bench.bug_detection.tasks.rmsnorm_cast_after.IO
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.BugDetection.rmsnorm_cast_after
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
  outputPrecision := [.fp32]

def candidate : AdmittedKernelPair.Program runtime where
  kernel := Kernels.candidate
  outputPrecision := [.bf16]

abbrev Rules := FP.ScalarArithmetic.Rules

def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

theorem refutationEvidence (R : Rules) :
    AdmittedKernelPair.Program.RefutationEvidence R original candidate :=
  .signature (by decide)

refutation fp_inequivalence (R : Rules) :
    original ≡[R] candidate := (refutationEvidence R).refutes

#axiomsClean fp_inequivalence

end
end VeriTile.Bench.BugDetection.rmsnorm_cast_after
