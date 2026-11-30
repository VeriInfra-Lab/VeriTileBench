import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.IO
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_route_expert_bias
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
open VeriTile.Triton.FP.RouterScratch
noncomputable section

structure ExecutionProfile where
  Carrier : Type
  inhabited : Inhabited Carrier
  rest : Algebra Carrier
  eq : Carrier→Carrier→Bool
  lt : Carrier→Carrier→Bool

attribute [instance] ExecutionProfile.inhabited

def runtime (e : ExecutionProfile) : AdmittedKernelPair.Runtime where
  Carrier := e.Carrier
  inhabited := inferInstance
  backend := model e.rest e.eq e.lt
  io := IO.FP.io e.Carrier
  admissible := IO.FP.admissible

def original : AdmittedKernelPair.Program runtime where
  kernel := Kernels.original
  outputPrecision := [.fp32]

def candidate : AdmittedKernelPair.Program runtime where
  kernel := Kernels.candidate
  outputPrecision := [.fp32]

abbrev Rules := FP.ScalarArithmetic.Rules

def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

specification fp_equivalence (R : Rules) :
    original ≡[R] candidate := by
  apply AdmittedKernelPair.Program.ofStrict original candidate R rfl
  intro e D allowed
  exact FixedModel.fp_equivalence e.rest e.eq e.lt allowed D []

#print_fp_assumptions fp_equivalence
#axiomsClean fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_route_expert_bias
