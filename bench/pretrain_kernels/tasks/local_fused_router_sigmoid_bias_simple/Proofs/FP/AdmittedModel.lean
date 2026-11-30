import bench.bug_detection.AdmittedScalarModel
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CleanWords
namespace VeriTile.Triton.FP.FusedRoute.AdmittedModel
open VeriTile Triton FP.Structural
open VeriTile.Bench.Examples.StableLogSumExpUnconditional.Model
open VeriTile.Triton.FP.FusedRoute.Exact (numberEq numberLt selected backend)
noncomputable section
def ordered : Algebra Number := { rest with
  compareEq := fun _ _ => some numberEq
  compareLt := fun _ _ => some numberLt }
def machine := VeriTile.Triton.FP.Software.strictFP32 ordered

theorem ordered_backend : selected machine = machine := by
  unfold selected backend VeriTile.Triton.FP.RouterScratch.model machine VeriTile.Triton.FP.Software.strictFP32 VeriTile.Triton.FP.Software.scalarFP32
  congr 1
  case e_literal =>
    funext p d x
    dsimp only
    by_cases cp : FP.Software.fp32Context p d <;> by_cases h : x = 0 <;> by_cases h1 : x = 1 <;> simp [cp, h, h1]
  case e_binary =>
    funext p d op a b
    dsimp only
    by_cases cp : FP.Software.fp32Context p d <;> cases op <;> simp [cp]
  case e_unary =>
    funext p op x
    dsimp only
    cases op <;> dsimp only <;> try rfl
    all_goals split <;> simp_all
  case e_fma => funext prec; cases prec <;> rfl
  case e_compareEq => funext p d; cases d <;> rfl
  case e_compareLt => funext p d; cases d <;> rfl
  case e_cast =>
    funext p src dst x
    dsimp only
    split <;> simp_all

theorem ordered_models (R : FP.ScalarArithmetic.Rules) :
    FP.Guarded.Models R.assumptions machine domain :=
  VeriTile.Bench.AdmittedKernelPair.strict_models ordered R

#axiomsClean ordered_backend
#axiomsClean ordered_models

end
end VeriTile.Triton.FP.FusedRoute.AdmittedModel
