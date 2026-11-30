import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogWord
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ScoreArithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogShift

open VeriTile Triton
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.HD256NonAbsorbScore (scaledHDScore)
open VeriTile.Triton.Random.RoundBridge (round_nonnegative packRounded)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (encode)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 12000000

private abbrev scoreValue := scaledHDScore
private abbrev Encoding := Fin 0x41000001

private theorem encoding_bound (x : ℝ) :
    ∃ p : Encoding, encode x = FP.Value.ofBits .fp32 p.val := by
  unfold encode
  exact ⟨_, rfl⟩

private theorem sign_of_bits (n : Nat) (bound : n < 0x80000000) :
    (FP.Value.ofBits .fp32 n).sign = Bool.false := by
  simp only [FP.Value.sign, FP.Value.raw, FP.Value.ofBits, BitVec.toNat_ofNat,
    FP.Format.width, FP.Format.fractionBits]
  norm_num
  omega

private theorem encode_decode (x : ℝ) : ∃ q : Rat, 0 ≤ q ∧ (encode x).decode = .finite Bool.false q := by
  obtain ⟨n, code⟩ := encoding_bound x
  rw [code]
  let bits := n.val
  have fit : bits < 0x41000001 := n.isLt
  have sign : (FP.Value.ofBits .fp32 bits).sign = Bool.false := sign_of_bits bits (by omega)
  have exp : (FP.Value.ofBits .fp32 bits).exponent ≠ 255 := by
    change (FP.Value.ofBits .fp32 bits).exponent ≠ 255
    simp only [FP.Value.exponent, FP.Value.raw, FP.Value.ofBits, BitVec.toNat_ofNat,
      FP.Format.width, FP.Format.fractionBits]
    norm_num
    rw [Nat.mod_eq_of_lt (by omega : bits < 4294967296)]
    omega
  unfold FP.Value.decode
  simp only [show (FP.Value.ofBits .fp32 n.val).exponent ≠ 255 from exp,
    beq_iff_eq, if_false, show (FP.Value.ofBits .fp32 n.val).sign = Bool.false from sign]
  refine ⟨_, ?_, rfl⟩
  exact mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _)) (FP.BitValueLaws.pow2_pos _).le

private theorem result_sign (exponent : Int) (significand : Nat) (bounded : significand < 2 ^ 24) :
    (if exponent > 127 then FP.Value.infinity .fp32 Bool.false
      else if significand < 2 ^ 23 then FP.Value.ofBits .fp32 significand
      else FP.Value.ofBits .fp32 ((exponent + 127).toNat * 2 ^ 23 + significand - 2 ^ 23)).sign = Bool.false := by
  by_cases overflow : exponent > 127
  · rw [if_pos overflow]
    rfl
  · rw [if_neg overflow]
    by_cases tiny : significand < 2 ^ 23
    · rw [if_pos tiny]
      exact sign_of_bits _ (by omega)
    · rw [if_neg tiny]
      exact sign_of_bits _ (by omega)

private theorem packing_sign (step : Int) (n : Nat) (bound : n ≤ 2 ^ 24) :
    (packRounded False step n).sign = Bool.false := by
  unfold packRounded
  dsimp only
  by_cases carry : n ≥ 2 ^ 24
  · simpa only [if_pos carry, if_false, decide_false, Nat.zero_add] using
      result_sign (step + 23 + 1) (n / 2) (by omega)
  · simpa only [if_neg carry, if_false, decide_false, Nat.zero_add] using
      result_sign (step + 23 + 0) n (by omega)

private theorem round_sign (q : Rat) (nonnegative : 0 ≤ q) :
    (FP.round .fp32 .ieeeValue q).sign = Bool.false := by
  rw [round_nonnegative q nonnegative]
  split
  · rfl
  · exact packing_sign _ _ (FP.BitValueRoundClassification.significand_upper .fp32 q nonnegative)

theorem lse_sign (x : ℝ) : (FP.add .ieeeValue scoreValue (encode x)).sign = Bool.false := by
  obtain ⟨q, nonnegative, decoded⟩ := encode_decode x
  have peak : (FP.prepare .ieeeValue scoreValue).decode =
      .finite Bool.false ((scoreValue.toRat?).getD 0) := by decide +kernel
  have peakPositive : 0 ≤ (scoreValue.toRat?).getD 0 := by decide +kernel
  rw [FP.add, peak, show FP.prepare .ieeeValue (encode x) = encode x from rfl, decoded]
  let magnitude := (scoreValue.toRat?).getD 0
  change (FP.round .fp32 .ieeeValue (magnitude + q)
    (if magnitude == 0 && q == 0 && Bool.false == Bool.false then Bool.false else Bool.false)).sign = Bool.false
  rw [ite_self]
  exact round_sign _ (add_nonneg peakPositive nonnegative)

theorem lse_not_nan (x : ℝ) : (FP.add .ieeeValue scoreValue (encode x)).isNaN = Bool.false := by
  obtain ⟨q, _, decoded⟩ := encode_decode x
  have peak : (FP.prepare .ieeeValue scoreValue).decode =
      .finite Bool.false ((scoreValue.toRat?).getD 0) := by decide +kernel
  rw [FP.add, peak, show FP.prepare .ieeeValue (encode x) = encode x from rfl, decoded]
  exact FP.BitValueRoundClassification.round_not_nan _ _ _

private theorem neg_fields (x : FP.Value .fp32) (sign : x.sign = Bool.false) :
    x.neg.sign = Bool.true ∧ x.neg.exponent = x.exponent ∧ x.neg.fraction = x.fraction := by
  have bound : x.raw < 0x80000000 := by
    have divided : x.raw / 0x80000000 = 0 := by
      simpa [FP.Value.sign, FP.Format.fractionBits] using sign
    omega
  have raw : x.neg.raw = 0x80000000 + x.raw := by
    unfold FP.Value.neg
    rw [sign]
    simp only [Bool.false_eq_true, if_false, FP.Value.raw, FP.Value.ofBits, BitVec.toNat_ofNat,
      FP.Format.width, FP.Format.fractionBits]
    norm_num
    change (2147483648 + x.raw % 2147483648) % 4294967296 = 2147483648 + x.raw
    omega
  simp only [FP.Value.sign, FP.Value.exponent, FP.Value.fraction, raw, FP.Format.fractionBits]
  norm_num at *
  omega

theorem sink_shift (x : ℝ) :
    FP.sub .ieeeValue negativeInfinity (FP.add .ieeeValue scoreValue (encode x)) =
      negativeInfinity := by
  let lse := FP.add .ieeeValue scoreValue (encode x)
  obtain ⟨sign, exp, frac⟩ := neg_fields lse (lse_sign x)
  change FP.sub .ieeeValue negativeInfinity lse = negativeInfinity
  rw [FP.sub, FP.add, show (FP.prepare .ieeeValue negativeInfinity).decode = .infinity Bool.true by decide +kernel,
    show FP.prepare .ieeeValue lse.neg = lse.neg from rfl]
  by_cases special : lse.exponent = 255
  · have zeroFraction : lse.fraction = 0 := by
      have known : lse.isNaN = Bool.false := lse_not_nan x
      simpa [FP.Value.isNaN, special] using known
    simp [FP.Value.decode, exp, frac, sign, special, zeroFraction, negativeInfinity]
  · simp [FP.Value.decode, exp, frac, sign, special, negativeInfinity]

#axiomsClean sink_shift

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogShift
