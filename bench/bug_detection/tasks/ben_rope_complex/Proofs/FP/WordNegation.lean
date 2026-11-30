import VeriTile.Triton.Float.ScalarOps
import VeriTile.Meta.StatementAudit
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

namespace VeriTile.Triton.FP.RopeComplex
open VeriTile Triton FP
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

abbrev word32 := FP.Value .fp32

theorem word_ext (a b : word32) (h : a.raw=b.raw) : a=b := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      simp only [FP.Value.raw] at h
      congr 1
      exact BitVec.eq_of_toNat_eq h

theorem toggle_word (a : Nat) :
    (FP.Value.ofBits .fp32 a).neg = FP.Value.ofBits .fp32 (a+2147483648) := by
  apply word_ext
  simp only [FP.Value.neg,FP.Value.sign,FP.Value.raw,FP.Value.ofBits,BitVec.toNat_ofNat,FP.Format.width,
    FP.Format.fractionBits, Nat.reduceAdd, Nat.reducePow]
  have first : a % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  split <;> rename_i h
  all_goals simp only [bne_iff_ne,ne_eq,decide_not,decide_eq_true_eq,Bool.not_eq_true] at h
  all_goals omega

theorem of_raw (a : word32) : FP.Value.ofBits .fp32 a.raw = a := by
  apply word_ext
  simp only [FP.Value.ofBits,FP.Value.raw,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt a.bits.isLt

theorem sign_flip (a : word32) : a.neg.sign = !a.sign := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, FP.Value.ofBits .fp32 n = a := ⟨a.raw,of_raw a⟩
  rw [toggle_word]
  simp only [FP.Value.sign,FP.Value.raw,FP.Value.ofBits,BitVec.toNat_ofNat,FP.Format.width,
    FP.Format.fractionBits,Nat.reduceAdd,Nat.reducePow]
  by_cases lower : n%4294967296 < 2147483648
  · have left : (n+2147483648)%4294967296/2147483648=1 := by omega
    have right : n%4294967296/2147483648=0 := by omega
    rw [left,right]
    decide
  · have left : (n+2147483648)%4294967296/2147483648=0 := by omega
    have right : n%4294967296/2147483648=1 := by omega
    rw [left,right]
    decide

theorem exponent_flip (a : word32) : a.neg.exponent = a.exponent := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, FP.Value.ofBits .fp32 n = a := ⟨a.raw,of_raw a⟩
  rw [toggle_word]
  simp only [FP.Value.exponent,FP.Value.raw,FP.Value.ofBits,BitVec.toNat_ofNat,FP.Format.width,
    FP.Format.fractionBits,Nat.reduceAdd,Nat.reducePow]
  omega

theorem fraction_flip (a : word32) : a.neg.fraction = a.fraction := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, FP.Value.ofBits .fp32 n = a := ⟨a.raw,of_raw a⟩
  rw [toggle_word]
  simp only [FP.Value.fraction,FP.Value.raw,FP.Value.ofBits,BitVec.toNat_ofNat,FP.Format.width,
    FP.Format.fractionBits,Nat.reduceAdd,Nat.reducePow]
  omega

def negateDecoded : FP.Decoded → FP.Decoded
  | .finite s m => .finite (!s) m
  | .infinity s => .infinity (!s)
  | .nan s signaling payload => .nan (!s) signaling payload

theorem decode_flip (a : word32) : a.neg.decode = negateDecoded a.decode := by
  unfold FP.Value.decode
  rw [exponent_flip,fraction_flip,sign_flip]
  by_cases exp : a.exponent == 255
  · by_cases frac : a.fraction == 0 <;> simp [exp, frac, negateDecoded]
  · simp [exp, negateDecoded]

#axiomsClean toggle_word
#axiomsClean of_raw
#axiomsClean sign_flip
#axiomsClean exponent_flip
#axiomsClean fraction_flip
#axiomsClean decode_flip
end VeriTile.Triton.FP.RopeComplex
