import bench.bug_detection.AdmittedKernelPair
import bench.bug_detection.FullDomainInterpretation
import bench.examples.StableLogSumExp.Proofs.UnconditionalModel

namespace VeriTile.Bench
open VeriTile Triton FP.Structural

private noncomputable abbrev M := Examples.StableLogSumExpUnconditional.Model.algebra
private theorem faithful : Function.Injective (ScalarRuleDomain.encode M) := Function.injective_id

example (x : FP.Value .fp32) (k : FP.GuardKind) :
    ScalarRuleDomain.domain M k x ↔ FP.Guarded.strictDomain k x :=
  ScalarRuleDomain.on_word M faithful k x

example : ¬ ScalarRuleDomain.domain M .finite (FP.Value.qNaN .fp32) := by
  intro h
  have finite := (ScalarRuleDomain.on_word M faithful .finite (FP.Value.qNaN .fp32)).mp h
  change (FP.Value.qNaN .fp32).toRat?.isSome = Bool.true at finite
  exact (by decide +kernel : ¬ (FP.Value.qNaN .fp32).toRat?.isSome = Bool.true) finite

example (R : FP.ScalarArithmetic.Rules) : ¬ ScalarRuleDomain.Models R.assumptions M :=
  ScalarRuleDomain.strictFP32_excludes_admission _ R

open scoped VeriTile.Spec
example {P : Type} {rt : P → AdmittedKernelPair.Runtime}
    (p q : AdmittedKernelPair.Program rt) (R : FP.ScalarArithmetic.Rules) (h : p ≡[R] q)
    (e : P) (hm : ScalarRuleDomain.Models R.assumptions (rt e).backend)
    (allowed : (rt e).io.Inputs → Prop) :
    let D := ScalarRuleDomain.domain (rt e).backend
    Spec.Equiv (p.launch e D allowed) (q.launch e D allowed) [] :=
  AdmittedKernelPair.Program.specialize R h e hm allowed

example {P : Type} {rt : P → AdmittedKernelPair.Runtime}
    (p q : AdmittedKernelPair.Program rt) (R : FP.ScalarArithmetic.Rules) :
    ¬ AdmittedKernelPair.Program.Numerical R.assumptions p q := by
  rintro ⟨⟨e, model⟩, _⟩
  exact ScalarRuleDomain.no_full_exact_model R (rt e).backend model

example {P : Type} {rt : P → AdmittedKernelPair.Runtime}
    (p q : AdmittedKernelPair.Program rt) (R : FP.ScalarArithmetic.Rules)
    (same : p.outputPrecision = q.outputPrecision) :
    ¬ AdmittedKernelPair.Program.RefutationEvidence R p q := by
  intro evidence
  cases evidence with
  | signature different => exact different same
  | execution e model _ _ => exact ScalarRuleDomain.no_full_exact_model R (rt e).backend model
end VeriTile.Bench
