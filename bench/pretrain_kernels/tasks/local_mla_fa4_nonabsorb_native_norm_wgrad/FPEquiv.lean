import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_wgrad.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_native_norm_wgrad
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
open VeriTile.Triton.FP.FA4NativeNorm.WeightGradient (execute capacities outsideOriginal outsideCandidate written104)
open VeriTile.Triton.FP.FA4NativeNorm (model)
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section

def runtime (e : (Algebra Word)) : AdmittedKernelPair.Runtime where
  Carrier := Word
  inhabited := inferInstance
  backend := model e
  io := IO.FP.io Word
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_native_norm_wgrad
