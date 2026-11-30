import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_deepgemm_linear_fwd_bias.IO
import bench.pretrain_kernels.tasks.local_deepgemm_linear_fwd_bias.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
noncomputable section

def runtime (e : (Algebra SourceGraph.Carrier)) : AdmittedKernelPair.Runtime where
  Carrier := SourceGraph.Carrier
  inhabited := inferInstance
  backend := SourceGraph.model e
  io := IO.FP.io SourceGraph.Carrier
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
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias
