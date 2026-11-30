import bench.bug_detection.ScalarRuleDomain
import VeriTile.Triton.Float.ScalarArithmetic

/-! A pair of single-launch sources shares its input contract and primitive
backend. Strict proofs transport without an empirical rule. A numerical step
requires successful typed IO for every interpretation that models the rules.
The two programs cannot choose different primitive backends. -/
namespace VeriTile.Bench.AdmittedKernelPair
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec
noncomputable section

structure Runtime where
  Carrier : Type
  inhabited : Inhabited Carrier
  backend : Algebra Carrier
  io : ProgramIO Carrier Carrier
  admissible : io.Inputs → Prop

attribute [instance] Runtime.inhabited

structure Model where
  Carrier : Type
  inhabited : Inhabited Carrier
  algebra : Algebra Carrier

attribute [instance] Model.inhabited

structure Program {Profile : Type u} (runtime : Profile → Runtime) where
  kernel : ComputeKernel
  outputPrecision : List TileDType

namespace Program
variable {Profile : Type u} {runtime : Profile → Runtime}

def launch (p : Program runtime) (e : Profile) (D : FP.Guarded.Domain (runtime e).Carrier)
    (allowed : (runtime e).io.Inputs → Prop) :
    ProgramIO.GuardedProgram (runtime e).io (fun v => (runtime e).admissible v ∧ allowed v) D where
  jobs := [{kernel := p.kernel, backend := (runtime e).backend, pids := fun _ => 0}]
  outputPrecision := p.outputPrecision

/-- The empty table preserves strict structural and source-execution proofs,
including reflexivity for identical source and launch context. -/
def Strict (p q : Program runtime) : Prop :=
  ∀ e allowed, let D := ScalarRuleDomain.domain (runtime e).backend
    Spec.Equiv (p.launch e D allowed) (q.launch e D allowed) []

def Numerical (rules : Spec.Assumptions FP.GuardedFragment) (p q : Program runtime) : Prop :=
  (∃ e, ScalarRuleDomain.Models rules (runtime e).backend) ∧
  ∀ e, ScalarRuleDomain.Models rules (runtime e).backend → ∀ allowed,
    let D := ScalarRuleDomain.domain (runtime e).backend
    ProgramIO.GuardedProgram.Equivalent (p.launch e D allowed) (q.launch e D allowed)

instance : Spec.ProgramSyntax (Program runtime) where
  Statement := FP.GuardedFragment
  theory := FP.Guarded.fp32Theory
  Signature := List TileDType
  signature := Program.outputPrecision
  body p := [⟨[], p.kernel.surfaceBody, .real, none⟩]
  sameContext := Eq
  structural := some Strict
  numerical := Numerical

theorem ofStrict (p q : Program runtime) (R : FP.ScalarArithmetic.Rules)
    (output : p.outputPrecision = q.outputPrecision) (h : ∀ e D allowed,
      Spec.Equiv (p.launch e D allowed) (q.launch e D allowed) []) :
    p ≡[R] q :=
  Spec.FloatingPoint.ofStructural (structural := Strict) rfl output (fun e allowed => h e _ allowed)

/-- A countermodel for a numerical derivation must interpret the complete
admitted table on the shared backend and domain. -/
theorem specialize {p q : Program runtime} (R : FP.ScalarArithmetic.Rules)
    (h : p ≡[R] q) (e : Profile)
    (models : ScalarRuleDomain.Models R.assumptions (runtime e).backend)
    (allowed : (runtime e).io.Inputs → Prop) :
    let D := ScalarRuleDomain.domain (runtime e).backend
    Spec.Equiv (p.launch e D allowed) (q.launch e D allowed) [] := by
  have deriv : Spec.ProgramDerivation Strict R.assumptions p q := h.derivation
  clear h
  induction deriv with
  | refl => exact Spec.FloatingPoint.refl _
  | «syntax» _ same _ => cases same; exact Spec.FloatingPoint.refl _
  | structural _ strict => exact strict e allowed
  | numerical sig step =>
    exact ProgramIO.GuardedProgram.of_equivalent _ _ sig (step.2 e models allowed) []
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A value or execution refutation identifies a full-domain countermodel.
Storage signatures can be distinguished directly, even for an unrealized theory. -/
inductive RefutationEvidence (R : FP.ScalarArithmetic.Rules) (p q : Program runtime) : Prop where
  | signature (different : p.outputPrecision ≠ q.outputPrecision)
  | execution (e : Profile) (models : ScalarRuleDomain.Models R.assumptions (runtime e).backend)
      (allowed : (runtime e).io.Inputs → Prop)
      (different : let D := ScalarRuleDomain.domain (runtime e).backend
        ¬ Spec.Equiv (p.launch e D allowed) (q.launch e D allowed) [])

theorem RefutationEvidence.refutes {R : FP.ScalarArithmetic.Rules} {p q : Program runtime}
    (evidence : RefutationEvidence R p q) : ¬ (p ≡[R] q) := by
  intro h
  cases evidence with
  | signature different => exact different h.sameSignature
  | execution e models allowed different => exact different (specialize R h e models allowed)

#axiomsClean RefutationEvidence.refutes
#axiomsClean ofStrict
#axiomsClean specialize
end Program
end
end VeriTile.Bench.AdmittedKernelPair
