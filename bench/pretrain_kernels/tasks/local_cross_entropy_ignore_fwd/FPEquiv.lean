import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.IO
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.LocalCrossEntropyIgnore
noncomputable section

def runtime (e : (Algebra Carrier)) : AdmittedKernelPair.Runtime where
  Carrier := Carrier
  inhabited := inferInstance
  backend := model e
  io := IO.FP.io Carrier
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
end VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd
