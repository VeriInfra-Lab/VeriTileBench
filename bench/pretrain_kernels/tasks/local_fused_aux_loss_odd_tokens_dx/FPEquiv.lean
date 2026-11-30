import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_fused_aux_loss_odd_tokens_dx.IO
import bench.pretrain_kernels.tasks.local_fused_aux_loss_odd_tokens_dx.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss_odd_tokens_dx
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
noncomputable section

def runtime (e : AdmittedKernelPair.Model) : AdmittedKernelPair.Runtime where
  Carrier := e.Carrier
  inhabited := inferInstance
  backend := FP.Software.fp32Storage e.algebra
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
  exact FixedModel.fp_equivalence e.algebra allowed D []

#print_fp_assumptions fp_equivalence
#axiomsClean fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss_odd_tokens_dx
