import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_rmsnorm_fwd.IO
import bench.pretrain_kernels.tasks.local_rmsnorm_fwd.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_rmsnorm_fwd
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
noncomputable section

def runtime (e : (Algebra (FP.Value .fp32))) : AdmittedKernelPair.Runtime where
  Carrier := (FP.Value .fp32)
  inhabited := inferInstance
  backend := SourceGraph.model (FP.Software.scalarFP32 e)
  io := IO.FP.io (FP.Value .fp32)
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
end VeriTile.Bench.PretrainKernels.local_rmsnorm_fwd
