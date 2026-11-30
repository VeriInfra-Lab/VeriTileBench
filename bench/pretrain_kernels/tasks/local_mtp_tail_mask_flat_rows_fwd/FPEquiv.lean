import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_mtp_tail_mask_flat_rows_fwd.IO
import bench.pretrain_kernels.tasks.local_mtp_tail_mask_flat_rows_fwd.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_mtp_tail_mask_flat_rows_fwd
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
noncomputable section

def runtime (e : AdmittedKernelPair.Model) : AdmittedKernelPair.Runtime where
  Carrier := e.Carrier
  inhabited := inferInstance
  backend := SourceGraph.model e.algebra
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
  exact FixedModel.fp_equivalence e.algebra allowed D []

#print_fp_assumptions fp_equivalence
#axiomsClean fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_mtp_tail_mask_flat_rows_fwd
