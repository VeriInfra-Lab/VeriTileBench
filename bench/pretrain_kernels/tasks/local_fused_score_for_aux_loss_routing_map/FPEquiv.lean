import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.IO
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
open VeriTile.Triton.FP.FusedRouteBias.AuxMap (execute capacities outsideOriginal outsideCandidate)
open VeriTile.Triton.FP.FusedRoute.Exact (selected Value32)
noncomputable section

def runtime (e : (Algebra Value32)) : AdmittedKernelPair.Runtime where
  Carrier := Value32
  inhabited := inferInstance
  backend := selected e
  io := IO.FP.io Value32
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
end VeriTile.Bench.PretrainKernels.local_fused_score_for_aux_loss_routing_map
