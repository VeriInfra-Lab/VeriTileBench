import bench.bug_detection.tasks.ben_rope_complex.Proofs.FP.WordNegation
import Lean

namespace VeriTile.Triton.FP.RopeComplex
open VeriTile Triton FP
set_option maxHeartbeats 7600000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

open Lean Elab Term in
elab "roundMagnitudeImpl" : term => do
  let some actual := Syntax.decodeNameLit
    "`_private.VeriTile.Triton.Float.BitValue.0.VeriTile.Triton.FP.roundMagnitude"
    | throwError "Unexpected rounding implementation name"
  return mkConst actual

theorem infinity_flip (s : Bool) :
    (FP.Value.infinity .fp32 s).neg = FP.Value.infinity .fp32 (!s) := by
  cases s <;> decide +kernel

theorem zero_flip (s : Bool) :
    (FP.Value.zero .fp32 s).neg = FP.Value.zero .fp32 (!s) := by
  cases s <;> decide +kernel

theorem toggle_twice_offset (v : Nat) :
    (FP.Value.ofBits .fp32 (2147483648+v)).neg = FP.Value.ofBits .fp32 v := by
  rw [toggle_word]
  apply word_ext
  simp only [FP.Value.raw,FP.Value.ofBits,BitVec.toNat_ofNat,FP.Format.width,
    FP.Format.fractionBits,Nat.reduceAdd,Nat.reducePow]
  omega

theorem normal_pack_flip (e m : Nat) (hm : 8388608 ≤ m) :
    (FP.Value.ofBits .fp32 (2147483648 + e*8388608 + m - 8388608)).neg =
      FP.Value.ofBits .fp32 (e*8388608 + m - 8388608) := by
  rw [show 2147483648 + e*8388608 + m - 8388608=
      2147483648+(e*8388608+m-8388608) by omega]
  exact toggle_twice_offset _

theorem normal_pack_flip_other (e m : Nat) (hm : 8388608 ≤ m) :
    (FP.Value.ofBits .fp32 (e*8388608 + m - 8388608)).neg =
      FP.Value.ofBits .fp32 (2147483648 + e*8388608 + m - 8388608) := by
  rw [toggle_word]
  exact congrArg (FP.Value.ofBits .fp32) (by omega)

theorem round_magnitude_sign (s : Bool) (q : Rat) :
    roundMagnitudeImpl .nearestEven s q = roundMagnitudeImpl .nearestEven Bool.false q := by
  cases s <;> rfl

/-- The magnitude rounding used by the IEEE nearest-even profile is independent
of the final sign bit. This is the same exponent, carry and significand
calculation as in FP.round. -/
def roundedFields (q : Rat) : Int × Nat :=
  let magnitude := q.abs
  let estimate : Int := (magnitude.num.natAbs.log2 : Int) - magnitude.den.log2
  let exponent := if magnitude < FP.pow2 estimate then estimate - 1 else estimate
  let step := max exponent (-126) - 23
  let m := roundMagnitudeImpl .nearestEven Bool.false (magnitude / FP.pow2 step)
  let carry := m ≥ 16777216
  (step+23+(if carry then 1 else 0), if carry then m / 2 else m)

def packRounded (s : Bool) (e : Int) (m : Nat) : word32 :=
  if e>127 then FP.Value.infinity .fp32 s
  else if m<8388608 then
    FP.Value.ofBits .fp32 ((if s then 2147483648 else 0) + m)
  else FP.Value.ofBits .fp32 ((if s then 2147483648 else 0) + (e+127).toNat*8388608 + m - 8388608)

theorem pack_rounding_flip (s : Bool) (e : Int) (m : Nat) :
    packRounded (!s) e m = (packRounded s e m).neg := by
  by_cases overflow : e>127
  · simpa only [packRounded,overflow,if_true] using (infinity_flip s).symm
  by_cases short : m<8388608
  · cases s
    · simp only [packRounded,overflow,short,if_false,if_true,Bool.not_false,Bool.false_eq_true,Nat.zero_add]
      rw [toggle_word,Nat.add_comm]
    · simp only [packRounded,overflow,short,if_false,if_true,Bool.not_true,Bool.false_eq_true,Nat.zero_add]
      exact (toggle_twice_offset _).symm
  · cases s
    · simp only [packRounded,overflow,short,if_false,if_true,Bool.not_false,Bool.false_eq_true,Nat.zero_add]
      exact (normal_pack_flip_other _ _ (Nat.le_of_not_lt short)).symm
    · simp only [packRounded,overflow,short,if_false,if_true,Bool.not_true,Bool.false_eq_true,Nat.zero_add]
      exact (normal_pack_flip _ _ (Nat.le_of_not_lt short)).symm

theorem round_layout (q : Rat) (s : Bool) (nz : q ≠ 0) :
    FP.round .fp32 .ieeeValue q s =
      packRounded (decide (q<0)) (roundedFields q).1 (roundedFields q).2 := by
  simp only [FP.round,beq_iff_eq,nz,if_false,FP.Config.ieeeValue,FP.Format.fractionBits,
    Nat.reduceAdd,Nat.reducePow,round_magnitude_sign,Bool.false_eq_true,roundedFields,packRounded,
    decide_eq_true_eq,Prod.fst,Prod.snd]
  rfl

theorem fields_neg (q : Rat) : roundedFields (-q)=roundedFields q := by
  simp only [roundedFields,Rat.abs_neg]

theorem signs_neg (q : Rat) (h : q ≠ 0) : decide (-q < 0) = !decide (q < 0) := by
  rcases lt_or_gt_of_ne h with left | right
  · have other : ¬ -q < 0 := not_lt_of_ge (neg_nonneg.mpr left.le)
    simp only [left,other,decide_true,decide_false,Bool.not_true]
  · have other : ¬ q<0 := not_lt_of_ge right.le
    simp only [neg_lt_zero.mpr right,other,decide_true,decide_false,Bool.not_false]

theorem round_flip (q : Rat) (zeroSign : Bool) :
    FP.round .fp32 .ieeeValue (-q) (!zeroSign) = (FP.round .fp32 .ieeeValue q zeroSign).neg := by
  by_cases isZero : q=0
  · simp only [isZero,neg_zero,FP.round,beq_self_eq_true,if_true,zero_flip]
  · rw [round_layout _ _ (neg_ne_zero.mpr isZero),round_layout _ _ isZero,fields_neg,signs_neg _ isZero]
    exact pack_rounding_flip _ _ _

#axiomsClean round_magnitude_sign
#axiomsClean round_layout
#axiomsClean fields_neg
#axiomsClean round_flip
end VeriTile.Triton.FP.RopeComplex
