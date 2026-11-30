import VeriTile.Triton.Float.ScalarArithmetic
import bench.examples.StableLogSumExp.Proofs.UnconditionalModel
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.DerivationExecution

namespace VeriTile.Bench.AdmittedKernelPair
open VeriTile Triton FP.Structural
open VeriTile.Bench.Examples.StableLogSumExpUnconditional.Model
noncomputable section

/-- Restricted-domain calculation for the two words +0 and +1.
The full-domain pair judgment has a distinct model type. -/
theorem strict_models (ops : Algebra Number) (R : FP.ScalarArithmetic.Rules) :
    FP.Guarded.Models R.assumptions (FP.Software.strictFP32 ops) domain := by
  apply FP.models_of_atoms (FP.Software.strictFP32 ops) domain R.assumptions
    (fun _ x _ => FP.Guarded.strict_word ops x) ?_
    (FP.strict_software_interpretation ops domain domain_strict)
  intro entry member
  obtain ⟨atom, _, he⟩ := List.mem_filterMap.mp member
  unfold FP.ScalarArithmetic.Atom.entry? at he
  split at he
  · cases he
  cases hr : atom.report? with
  | none => simp [hr] at he
  | some row =>
    simp only [hr, Option.map_some, Option.some.injEq] at he
    subst entry
    apply List.Forall₂.cons _ List.Forall₂.nil
    apply FP.ScalarArithmetic.fragmentSound_of_values
    intro a b c domainHolds
    have eqn := arithmetic_values atom a b c domainHolds
    cases atom <;>
      simpa only [FP.ScalarArithmetic.leftValue, FP.ScalarArithmetic.rightValue,
        FP.ScalarArithmetic.add, FP.ScalarArithmetic.sub, FP.ScalarArithmetic.mul,
        FP.ScalarArithmetic.div, FP.ScalarArithmetic.zero, FP.ScalarArithmetic.one,
        algebra, FP.Software.strictFP32, FP.Software.scalarFP32,
        FP.Software.fp32Context, if_true, Bool.true_eq, eq_self, if_pos,
        one_ne_zero, if_false] using eqn

theorem scalar_models (R : FP.ScalarArithmetic.Rules) :
    FP.Guarded.Models R.assumptions algebra domain := strict_models rest R

#axiomsClean strict_models
#axiomsClean scalar_models
end
end VeriTile.Bench.AdmittedKernelPair
