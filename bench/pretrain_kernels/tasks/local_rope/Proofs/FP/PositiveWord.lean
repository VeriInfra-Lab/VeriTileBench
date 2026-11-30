import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.PhaseWords
import VeriTile.Triton.Float.BitValueRoundClassification
import VeriTile.Triton.Float.CountConversionExact

namespace VeriTile.Triton.FP.RopeLayout
open VeriTile Triton FP
open FP.BitValueRoundClassification
open VeriTile.Triton.Random.RoundBridge
noncomputable section
set_option maxHeartbeats 4000000

private theorem low_word_sign (n : Nat) (low : n<2147483648) :
    (Value.ofBits .fp32 n).sign=Bool.false := by
  simp only [Value.sign,Value.raw,Value.ofBits,Format.fractionBits,Format.width,BitVec.toNat_ofNat]
  have below : n<2^32 := by omega
  rw [Nat.mod_eq_of_lt below, Nat.div_eq_of_lt low]
  rfl

theorem nonnegative_round_sign (q : Rat) (hq : 0≤q) :
    (FP.round .fp32 .ieeeValue q Bool.false).sign=Bool.false := by
  rw [VeriTile.Triton.Random.RoundBridge.round_nonnegative q hq]
  split
  · rfl
  · let step := VeriTile.Triton.Random.RoundBridge.roundStep q
    let n := roundRat (q / FP.pow2 step)
    let carry := n≥16777216
    let sig := if carry then n/2 else n
    let exponent : Int := step+23+(if carry then 1 else 0)
    have fit : n≤16777216 := significand_upper .fp32 q hq
    have sigFit : sig<16777216 := by
      unfold sig carry
      split <;> omega
    change (if exponent>127 then Value.infinity .fp32 Bool.false
      else if sig<8388608 then Value.ofBits .fp32 (0+sig)
      else Value.ofBits .fp32 (0+(exponent+127).toNat*8388608+sig-8388608)).sign=Bool.false
    split
    · rfl
    · split
      · exact low_word_sign _ (by omega)
      · apply low_word_sign
        have fitExp : (exponent+127).toNat≤254 := by omega
        omega

theorem positive_word_no_negative_zero (x : Value .fp32) (positive : x.sign=Bool.false) :
    x.decode ≠ .finite Bool.true 0 := by
  intro contradiction
  simp only [Value.decode,positive] at contradiction
  split at contradiction
  · split at contradiction <;> cases contradiction
  · cases contradiction

theorem nonnegative_product_sign (x y : Value .fp32)
    (a b : Rat) (an : 0≤a) (bn : 0≤b)
    (left : x.decode=.finite Bool.false a) (right : y.decode=.finite Bool.false b) :
    (FP.mul .ieeeValue x y).sign=Bool.false := by
  unfold FP.mul
  simp only [FP.CastExact.prepare_ieee,left,right]
  change (FP.round .fp32 .ieeeValue (a*b) Bool.false).sign=Bool.false
  exact nonnegative_round_sign _ (mul_nonneg an bn)

theorem single_positive_product (x y : Value .fp32)
    (a b : Rat) (an : 0≤a) (bn : 0≤b)
    (left : x.decode=.finite Bool.false a) (right : y.decode=.finite Bool.false b) :
    FP.add .ieeeValue (Value.zero .fp32) (FP.mul .ieeeValue x y) = FP.mul .ieeeValue y x := by
  have signOfProduct := nonnegative_product_sign x y a b an bn left right
  have noNegativeZero := positive_word_no_negative_zero (FP.mul .ieeeValue x y) signOfProduct
  have exactProduct : FP.mul .ieeeValue x y = FP.round .fp32 .ieeeValue (a*b) := by
    unfold FP.mul
    simp only [FP.CastExact.prepare_ieee,left,right]
    rfl
  have nonNaN : (FP.mul .ieeeValue x y).isNaN=Bool.false := by
    rw [exactProduct]
    exact round_not_nan .fp32 _ Bool.false
  change FP.add .ieeeValue VeriTile.Triton.FP.PermuteProbabilityPair.zero32 (FP.mul .ieeeValue x y) = _
  rw [zero_accumulate_cast _ noNegativeZero,FP.CastExact.cast_same_of_not_nan _ nonNaN]
  exact FP.ScalarOpsLaws.mul_comm .ieeeValue x y

theorem position_decode (i : Fin 128) :
    (castPosition i.val).f32.decode = .finite Bool.false (i.val : Rat) :=
  FP.CountConversion.Exact.fromNat_decode i.val (by
    have bound := i.isLt
    norm_num [FP.CountConversion.Exact.limit]
    omega)

#axiomsClean single_positive_product
#axiomsClean position_decode
#axiomsClean positive_word_no_negative_zero
#axiomsClean nonnegative_round_sign
#axiomsClean nonnegative_product_sign
end
end VeriTile.Triton.FP.RopeLayout
