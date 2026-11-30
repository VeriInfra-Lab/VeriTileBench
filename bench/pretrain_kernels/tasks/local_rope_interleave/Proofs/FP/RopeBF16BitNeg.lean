import VeriTile.Triton.Float.ScalarOpsLaws
import VeriTile.Triton.Float.CastExact.SameFormat

namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP
noncomputable section
set_option maxHeartbeats 8000000

private theorem raw_bound (x : Value .bf16) : x.raw < 65536 := x.bits.isLt

theorem neg_encoding (payload : Nat) (fit : payload<32768) (s : Bool) :
    (Value.ofBits .bf16 ((if s then 32768 else 0)+payload)).neg =
      Value.ofBits .bf16 ((if !s then 32768 else 0)+payload) := by
  have raw : (Value.ofBits .bf16 ((if s then 32768 else 0)+payload)).raw =
      (if s then 32768 else 0)+payload := by
    unfold Value.raw Value.ofBits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have : 2^Format.bf16.width=65536 := rfl
    rw [this]
    cases s <;> simp <;> omega
  have signWord : (Value.ofBits .bf16 ((if s then 32768 else 0)+payload)).sign=s := by
    unfold Value.sign
    rw [raw]
    change (((if s then 32768 else 0)+payload)/32768 != 0) = s
    cases s
    · simp [Nat.div_eq_of_lt fit]
    · simp
  unfold Value.neg
  rw [signWord,raw]
  have low : ((if s then 32768 else 0)+payload)%32768=payload := by cases s <;> simp <;> omega
  change Value.ofBits .bf16 ((if s then 0 else 32768)+((if s then 32768 else 0)+payload)%32768) = _
  rw [low]
  cases s <;> rfl

private theorem raw_neg (x : Value .bf16) :
    x.neg.raw = (if x.sign then 0 else 32768)+x.raw%32768 := by
  have clen := raw_bound x
  have range : (if x.sign then 0 else 32768)+x.raw%32768 <65536 := by split <;> omega
  unfold Value.neg
  change (Value.ofBits .bf16 ((if x.sign then 0 else 32768)+x.raw%32768)).raw = _
  simp only [Value.raw,Value.ofBits,BitVec.toNat_ofNat,Format.width,Format.fractionBits]
  norm_num only [Nat.reduceAdd,Nat.reducePow]
  change (((if x.sign then 0 else 32768)+x.raw%32768)%65536) =
    (if x.sign then 0 else 32768)+x.raw%32768
  rw [Nat.mod_eq_of_lt range]

theorem neg_sign (x : Value .bf16) : x.neg.sign = !x.sign := by
  conv_lhs => unfold Value.sign
  rw [raw_neg]
  change (((if x.sign then 0 else 32768)+x.raw%32768)/32768 != 0) = !x.sign
  cases x.sign
  · have : (32768+x.raw%32768)/32768=1 := by omega
    simp [this]
  · simp [Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0<32768))]

theorem neg_exponent (x : Value .bf16) : x.neg.exponent=x.exponent := by
  unfold Value.exponent
  rw [raw_neg]
  change (((if x.sign then 0 else 32768)+x.raw%32768)/128)%256=(x.raw/128)%256
  split <;> omega

theorem neg_fraction (x : Value .bf16) : x.neg.fraction=x.fraction := by
  unfold Value.fraction
  rw [raw_neg]
  change ((if x.sign then 0 else 32768)+x.raw%32768)%128=x.raw%128
  split <;> omega

theorem neg_decode (x : Value .bf16) :
    x.neg.decode = match x.decode with
      | .finite s q => .finite (!s) q
      | .infinity s => .infinity (!s)
      | .nan s quiet payload => .nan (!s) quiet payload := by
  unfold Value.decode
  rw [neg_sign,neg_exponent,neg_fraction]
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem neg_zero (s : Bool) : (Value.zero .bf16 s).neg=Value.zero .bf16 (!s) := by cases s <;> decide +kernel

theorem neg_infinity (s : Bool) : (Value.infinity .bf16 s).neg=Value.infinity .bf16 (!s) := by cases s <;> decide +kernel

#axiomsClean neg_encoding
#axiomsClean neg_decode
#axiomsClean neg_zero
#axiomsClean neg_infinity
end
end VeriTile.Triton.FP.RopeLayout.Interleave
