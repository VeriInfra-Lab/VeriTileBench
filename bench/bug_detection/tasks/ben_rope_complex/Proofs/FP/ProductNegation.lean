import bench.bug_detection.tasks.ben_rope_complex.Proofs.FP.RoundingNegation

namespace VeriTile.Triton.FP.RopeComplex
open VeriTile Triton FP
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

theorem prepare_ieee (a : word32) : FP.prepare .ieeeValue a = a := rfl

/-- Negating one input negates a non-NaN product. Invalid or NaN
products are both canonical quiet NaN in this software profile. -/
theorem product_flip_or_nan (a b : word32) :
    FP.mul .ieeeValue a.neg b = (FP.mul .ieeeValue a b).neg ∨
      (FP.mul .ieeeValue a.neg b = FP.Value.qNaN .fp32 ∧
        FP.mul .ieeeValue a b = FP.Value.qNaN .fp32) := by
  simp only [FP.mul,prepare_ieee,decode_flip]
  cases ha : a.decode with
  | nan s sig payload =>
    cases b.decode <;> exact Or.inr ⟨rfl,rfl⟩
  | infinity aSign =>
    cases hb : b.decode with
    | nan s sig payload =>
      exact Or.inr ⟨rfl,rfl⟩
    | infinity bSign =>
      left
      cases aSign <;> cases bSign <;> decide +kernel
    | finite bSign val =>
      by_cases zero : val=0
      · right
        simp [negateDecoded,zero]
      · left
        simp only [negateDecoded,beq_iff_eq,zero,if_false,infinity_flip]
        cases aSign <;> cases bSign <;> rfl
  | finite aSign av =>
    cases hb : b.decode with
    | nan s sig payload =>
      exact Or.inr ⟨rfl,rfl⟩
    | infinity bSign =>
      by_cases zero : av=0
      · right
        simp [negateDecoded,zero]
      · left
        simp only [negateDecoded,beq_iff_eq,zero,if_false,infinity_flip]
        cases aSign <;> cases bSign <;> rfl
    | finite bSign bv =>
      left
      cases aSign <;> cases bSign
      · exact round_flip (av*bv) Bool.false
      · simpa only [neg_neg] using round_flip (-(av*bv)) Bool.true
      · simpa only [neg_neg] using round_flip (-(av*bv)) Bool.true
      · exact round_flip (av*bv) Bool.false

theorem qnan_decoded :
    (FP.Value.qNaN .fp32).decode = .nan Bool.false Bool.false 4194304 := by decide +kernel

theorem adds_nan (a : word32) :
    FP.add .ieeeValue a (FP.Value.qNaN .fp32) =
      FP.add .ieeeValue a (FP.Value.qNaN .fp32).neg := by
  simp only [FP.add,prepare_ieee,decode_flip,qnan_decoded,negateDecoded]
  cases a.decode <;> rfl

theorem subtract_product (x a b : word32) :
    FP.add .ieeeValue x (FP.mul .ieeeValue a.neg b) =
      FP.sub .ieeeValue x (FP.mul .ieeeValue a b) := by
  unfold FP.sub
  rcases product_flip_or_nan a b with flip | ⟨negative,positive⟩
  · rw [flip]
  · rw [negative,positive]
    exact adds_nan x

#axiomsClean product_flip_or_nan
#axiomsClean qnan_decoded
#axiomsClean adds_nan
#axiomsClean subtract_product
end VeriTile.Triton.FP.RopeComplex
