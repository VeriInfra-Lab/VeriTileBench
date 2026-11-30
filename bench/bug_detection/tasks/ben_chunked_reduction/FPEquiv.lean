import bench.bug_detection.FullDomainInterpretation
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.Admitted
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.ExactWitness
import VeriTile.Meta.StatementAudit

namespace VeriTile.Bench.BugDetection.ben_chunked_reduction
open VeriTile Triton
open scoped VeriTile.Spec
noncomputable section

/-- Both launches read the complete 16 × 2048 BF16 input and the 2048 FP32
weights and write every BF16 output. Each FP32 sum follows its supplied
reduction tree. The carrier, shared backend and operand domain are universally quantified. The
backend must validate the rules on that domain, and every operand used to
rewrite the two trees must satisfy its finite guard there. -/
def original : Admitted.Program where
  kernel := Kernels.original

def candidate : Admitted.Program where
  kernel := Kernels.candidate

abbrev Rules := FP.ScalarArithmetic.Rules

/-- Named goal used by the task catalog. -/
def equivalenceProblem (R : Rules) : Prop := original ≡[R] candidate

abbrev inequivalenceProblem (R : Rules) : Prop := ¬ equivalenceProblem R

/-- Reordering the two FP32 reduction trees preserves the task's IO under
the admitted rules and the finite-operand contract. -/
specification fp_equivalence (R : Rules) :
    original ≡[R] candidate := by
  exact Spec.FloatingPoint.ofNumerical (lhs := original) (rhs := candidate)
    (structural := fun _ _ => False) rfl rfl (Admitted.execution_under_rules R)

#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

/-- The full IEEE FP32 domain admits no faithful exact interpretation of the
rule table. Rounded ADD-ASSOC fails there. The public equivalence is
conditional on a domain model and its operand guards. On unrestricted
IEEE inputs, `fp_counterexample` exhibits distinct BF16 output bits. -/
theorem no_realization (R : Rules) : ¬ ∃ M : FP.Structural.Algebra ben_mask_add_vs_fill.SourceGraph.Carrier,
    ScalarRuleDomain.Models R.assumptions M :=
  fun ⟨M, model⟩ => ScalarRuleDomain.no_full_exact_model R M model

#axiomsClean no_realization

end
end VeriTile.Bench.BugDetection.ben_chunked_reduction
