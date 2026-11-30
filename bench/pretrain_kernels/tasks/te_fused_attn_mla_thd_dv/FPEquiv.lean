import bench.bug_detection.AdmittedKernelPair
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dv.IO
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dv.Proofs.FP.FixedModel

namespace VeriTile.Bench.PretrainKernels.te_fused_attn_mla_thd_dv
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
open FixedModel
open VeriTile.Triton.FP.FA4NativeNorm.TEValueGradient (execute capacities outsideOriginal outsideCandidate written20)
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
end VeriTile.Bench.PretrainKernels.te_fused_attn_mla_thd_dv
