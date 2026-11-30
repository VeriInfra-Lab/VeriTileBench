import bench.bug_detection.AdmittedKernelPair
import bench.bug_detection.tasks.ben_rope_complex.IO
import bench.bug_detection.tasks.ben_rope_complex.Proofs.FP.FixedModel

namespace VeriTile.Bench.BugDetection.ben_rope_complex
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
open VeriTile.Triton.FP.RotaryPair (Carrier offset matrix_bound)
open VeriTile.Triton.FP.RopeComplex
noncomputable section

def runtime (e : (Algebra Carrier)) : AdmittedKernelPair.Runtime where
  Carrier := Carrier
  inhabited := inferInstance
  backend := model e
  io := IO.FP.io Carrier
  admissible := IO.FP.admissible

def original : AdmittedKernelPair.Program runtime where
  kernel := Kernels.original
  outputPrecision := [.bf16]

def candidate : AdmittedKernelPair.Program runtime where
  kernel := Kernels.candidate
  outputPrecision := [.bf16]

abbrev Rules := FP.ScalarArithmetic.Rules

def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

specification fp_equivalence (R : Rules) :
    original ≡[R] candidate := by
  apply AdmittedKernelPair.Program.ofStrict original candidate R rfl
  intro e D allowed
  exact FixedModel.fp_equivalence e allowed D []

#print_fp_assumptions fp_equivalence
#axiomsClean fp_equivalence

end
end VeriTile.Bench.BugDetection.ben_rope_complex
