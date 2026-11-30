import bench.bug_detection.AdmittedKernelPair
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.AdmittedWitness
import bench.bug_detection.tasks.ben_embedding_onehot.IO

namespace VeriTile.Bench.BugDetection.ben_embedding_onehot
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

/-- The concrete witness backend violates ADD-ASSOC at finite FP32 operands
2^24, 1 and 1. -/
theorem witness_excludes_admission (R : Rules) :
    ¬ ScalarRuleDomain.Models R.assumptions AdmittedWitness.machine :=
  AdmittedWitness.machine_excludes_admission R

#axiomsClean witness_excludes_admission

def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

end
end VeriTile.Bench.BugDetection.ben_embedding_onehot
