import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.IO
import bench.pretrain_kernels.tasks.local_fused_hc_pre_post_fwd.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_fused_hc_pre_post_fwd
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
open VeriTile.Triton.FP.FA4NativeNorm.HCPrePostFwd (execute capacities outsideOriginal outsideCandidate written12)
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
  exact FixedModel.fp_equivalence e allowed D []

#print_fp_assumptions fp_equivalence
#axiomsClean fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_fused_hc_pre_post_fwd
