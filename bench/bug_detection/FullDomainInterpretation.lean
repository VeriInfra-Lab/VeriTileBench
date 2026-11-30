import bench.bug_detection.StrictScalarRuleDomain

namespace VeriTile.Bench.ScalarRuleDomain
open VeriTile Triton FP FP.Structural FP.Guarded
open _root_.VeriTile.Triton.FP.ScalarArithmetic (ref plus)
noncomputable section

private def literalWord (x : FP.Value .fp32) (name : String) : ComputeStmt :=
  .assign .real [] name (.compute (.const (dtype := .fp32) ⟨x.bits⟩))

private def sumFragment (x y : FP.Value .fp32) : GuardedFragment :=
  ⟨[], [literalWord x "a", literalWord y "b",
    .assign .real [] "out" (.compute (.alg .fp32 (plus (ref "a") (ref "b"))))], .real, none⟩

private def constantFragment (x : FP.Value .fp32) : GuardedFragment :=
  ⟨[], [literalWord x "out"], .real, none⟩

/-- Strict execution can fold the sum of any two FP32 literals. -/
private theorem fold_sum (x y : FP.Value .fp32) :
    StrictFragmentSound (sumFragment x y) (constantFragment (FP.add .ieeeValue x y)) := by
  refine ⟨rfl, fun ops s _ => ?_⟩
  simp [sumFragment, constantFragment, literalWord, fragmentAlgebra, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, ComputeDType.eraseDType, plus, ref, numeric, State.setReg,
    Software.strictFP32, Software.scalarFP32, Software.fp32Context]
  rfl

private theorem model_add {α : Type} [Inhabited α] (R : FP.ScalarArithmetic.Rules)
    (M : Algebra α) (m : Models R.assumptions M) (x y : FP.Value .fp32) :
    FP.ScalarArithmetic.add M (encode M x) (encode M y) = encode M (FP.add .ieeeValue x y) := by
  let s := wordBase M
  let p := sumFragment x y
  let q := constantFragment (FP.add .ieeeValue x y)
  have h := m.laws.2 p q (strict_derivation _ (fold_sum x y)) s (wordBase_state M)
    (by intro g hg; cases hg) (by intro g hg; cases hg)
  let a := encode M x
  let b := encode M y
  let left := (((s.setReg "a" .real [] (fun _ => a)).setReg "b" .real [] (fun _ => b)).setReg
    "out" .real [] (fun _ => FP.ScalarArithmetic.add M a b))
  let right := s.setReg "out" .real [] (fun _ => encode M (FP.add .ieeeValue x y))
  have obs := h left right (by
    simp [p, left, a, b, sumFragment, literalWord, fragmentAlgebra, run, step, evalExpr,
      evalComputeOp, evalOp_unfold, ComputeDType.eraseDType, plus, ref, numeric, State.setReg,
      FP.ScalarArithmetic.add, encode]
    rfl) (by
    simp [q, right, constantFragment, literalWord, fragmentAlgebra, run, step, evalExpr,
      evalComputeOp, ComputeDType.eraseDType, State.setReg, encode])
  exact congrFun (Option.some.inj obs) PUnit.unit

/-- Strict constant folding forces rounded FP32 addition on every encoded word.
ADD-ASSOC in the current table disagrees on three finite operands. There is
no faithful interpretation of both as exact equations on the full domain. -/
theorem no_full_exact_model {α : Type} [Inhabited α] (R : FP.ScalarArithmetic.Rules)
    (M : Algebra α) : ¬ Models R.assumptions M := by
  intro m
  apply ExactFP32Addition.excludes_of_embedding R M (domain M) (encode M) m.faithful
    (model_add R M m) _ _ m.laws
  · refine ⟨_, ?_, rfl⟩
    change ExactFP32Addition.big.toRat?.isSome = Bool.true
    decide +kernel
  · refine ⟨_, ?_, rfl⟩
    change ExactFP32Addition.one.toRat?.isSome = Bool.true
    decide +kernel

#axiomsClean no_full_exact_model
end
end VeriTile.Bench.ScalarRuleDomain
