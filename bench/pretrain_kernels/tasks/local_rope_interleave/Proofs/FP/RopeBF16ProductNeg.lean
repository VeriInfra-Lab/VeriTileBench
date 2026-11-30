import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.RopeBF16RoundNeg
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

theorem prepare_ieee (a : (FP.Value .bf16)) : FP.prepare .ieeeValue a = a := rfl

/-- Negating one input negates a non-NaN product. Invalid or NaN
products are both canonical quiet NaN in this software profile. -/
theorem product_flip_or_nan (a b : (FP.Value .bf16)) :
    FP.mul .ieeeValue a.neg b = (FP.mul .ieeeValue a b).neg ∨
      (FP.mul .ieeeValue a.neg b = FP.Value.qNaN .bf16 ∧
        FP.mul .ieeeValue a b = FP.Value.qNaN .bf16) := by
  simp only [FP.mul,prepare_ieee,neg_decode]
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
        simp [zero]
      · left
        simp only [beq_iff_eq,zero,if_false,neg_infinity]
        cases aSign <;> cases bSign <;> rfl
  | finite aSign av =>
    cases hb : b.decode with
    | nan s sig payload =>
      exact Or.inr ⟨rfl,rfl⟩
    | infinity bSign =>
      by_cases zero : av=0
      · right
        simp [zero]
      · left
        simp only [beq_iff_eq,zero,if_false,neg_infinity]
        cases aSign <;> cases bSign <;> rfl
    | finite bSign bv =>
      left
      cases aSign <;> cases bSign
      · exact round_flip (av*bv) Bool.false
      · simpa only [neg_neg] using round_flip (-(av*bv)) Bool.true
      · simpa only [neg_neg] using round_flip (-(av*bv)) Bool.true
      · exact round_flip (av*bv) Bool.false

theorem qnan_decoded :
    (FP.Value.qNaN .bf16).decode = .nan Bool.false Bool.false 64 := by decide +kernel

theorem adds_nan (a : (FP.Value .bf16)) :
    FP.add .ieeeValue a (FP.Value.qNaN .bf16) =
      FP.add .ieeeValue a (FP.Value.qNaN .bf16).neg := by
  simp only [FP.add,prepare_ieee,neg_decode,qnan_decoded]
  cases a.decode <;> rfl

theorem subtract_product (x a b : (FP.Value .bf16)) :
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
end VeriTile.Triton.FP.RopeLayout.Interleave
