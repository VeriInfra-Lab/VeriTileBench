import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_fwd.IO
import bench.pretrain_kernels.tasks.local_deepgemm_grouped_fwd.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_fwd
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
noncomputable section

structure ExecutionProfile where
  Carrier : Type
  inhabited : Inhabited Carrier
  M : Algebra Carrier
  dot1 : FP.DeepGemmGroupedForward.DotFn1 Carrier 128
  hdot1 : FP.DeepGemmGroupedForward.DotSupported1 M 128 dot1
  dot2 : FP.DeepGemmGroupedForward.DotFn2 Carrier 128
  hdot2 : FP.DeepGemmGroupedForward.DotSupported2 M 128 dot2

attribute [instance] ExecutionProfile.inhabited

def runtime (e : ExecutionProfile) : AdmittedKernelPair.Runtime where
  Carrier := e.Carrier
  inhabited := inferInstance
  backend := e.M
  io := IO.FP.io e.Carrier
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
  exact FixedModel.fp_equivalence e.M e.dot1 e.hdot1 e.dot2 e.hdot2 allowed D []

#print_fp_assumptions fp_equivalence
#axiomsClean fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_grouped_fwd
