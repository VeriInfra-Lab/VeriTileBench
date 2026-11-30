import bench.examples.StableLogSumExp.Proofs.UnconditionalModel
import bench.bug_detection.StrictScalarRuleDomain
import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.IO

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad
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
    ¬ ScalarRuleDomain.Models R.assumptions Examples.StableLogSumExpUnconditional.Model.algebra :=
  ScalarRuleDomain.strictFP32_excludes_admission Examples.StableLogSumExpUnconditional.Model.rest R

#axiomsClean witness_excludes_admission

def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad
