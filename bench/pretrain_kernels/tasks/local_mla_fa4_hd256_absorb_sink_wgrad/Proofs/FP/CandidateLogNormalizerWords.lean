import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import VeriTile.Triton.Float.BitValueRoundClassification

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateLogNormalizerWords

open VeriTile Triton
open VeriTile.Triton.FP.HD256NonAbsorbScore (scaledHDScore newCausalHDWord)
open VeriTile.Triton.FP.NonAbsorbWideScore (causalOff)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.Random.RoundBridge (pow2_eq_zpow roundStep round_nonnegative roundRat roundRat_formula packRounded)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (encode)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (logSumExp)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

private theorem pow2_mono : Monotone FP.pow2 := by
  intro a b le
  rw [pow2_eq_zpow, pow2_eq_zpow]
  exact zpow_le_zpow_right₀ (by norm_num) le

private theorem absolute_fraction (q : Rat) (nonnegative : 0 ≤ q) :
    (q.num.natAbs : Rat) / q.den = q := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr nonnegative)]
  exact Rat.num_div_den q

private theorem estimate_lower (q : Rat) (positive : 0 < q) :
    FP.pow2 ((q.num.natAbs.log2 : Int) - q.den.log2 - 1) ≤ q := by
  have numerator : q.num.natAbs ≠ 0 := by
    intro zero
    have h := absolute_fraction q positive.le
    rw [zero, Nat.cast_zero, zero_div] at h
    exact (ne_of_gt positive) h.symm
  have nlo : (2 : Rat)^q.num.natAbs.log2 ≤ q.num.natAbs := by
    exact_mod_cast Nat.log2_self_le numerator
  have dhi : (q.den : Rat) < (2 : Rat)^(q.den.log2+1) := by
    exact_mod_cast Nat.lt_log2_self (n := q.den)
  calc
    FP.pow2 ((q.num.natAbs.log2 : Int) - q.den.log2 - 1) =
        (2 : Rat)^q.num.natAbs.log2 / (2 : Rat)^(q.den.log2+1) := by
      rw [pow2_eq_zpow, show (q.num.natAbs.log2 : Int) - q.den.log2 - 1 =
        (q.num.natAbs.log2 : Int) - ((q.den.log2 + 1 : Nat) : Int) by omega,
        zpow_sub₀ (by norm_num : (2 : Rat) ≠ 0), zpow_natCast, zpow_natCast]
    _ ≤ (q.num.natAbs : Rat) / (2 : Rat)^(q.den.log2+1) :=
      div_le_div_of_nonneg_right nlo (by positivity)
    _ ≤ (q.num.natAbs : Rat) / q.den :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast q.den_pos) dhi.le
    _ = q := absolute_fraction q positive.le

private theorem binade_step (q : Rat) (lower : FP.pow2 123 ≤ q) (upper : q < FP.pow2 124) :
    roundStep q = 100 := by
  let estimate : Int := (q.num.natAbs.log2 : Int) - q.den.log2
  let exponent : Int := if q < FP.pow2 estimate then estimate - 1 else estimate
  have positive := (FP.BitValueLaws.pow2_pos 123).trans_le lower
  have low : FP.pow2 exponent ≤ q := by
    dsimp only [exponent]
    split
    · exact estimate_lower q positive
    · exact le_of_not_gt ‹¬ q < FP.pow2 estimate›
  have high : q < FP.pow2 (exponent + 1) := by
    dsimp only [exponent]
    split
    · simpa only [sub_add_cancel] using ‹q < FP.pow2 estimate›
    · exact FP.BitValueRoundClassification.estimate_upper q positive.le
  have exactExponent : exponent = 123 := by
    apply le_antisymm
    · by_contra! large
      exact (not_lt_of_ge ((pow2_mono (show 124 ≤ exponent by omega)).trans low)) upper
    · by_contra! small
      exact (not_lt_of_ge ((pow2_mono (show exponent + 1 ≤ 123 by omega)).trans lower)) high
  change max exponent (-126) - 23 = 100
  rw [exactExponent]
  decide

private theorem round_close (q : Rat) (n : Nat) (lower : (n : Rat) ≤ q)
    (upper : q < n + (1 : Rat) / 2) : roundRat q = n := by
  have nonnegative : 0 ≤ q := (Nat.cast_nonneg n).trans lower
  have denPos : (0 : Rat) < q.den := by exact_mod_cast q.den_pos
  have fraction := absolute_fraction q nonnegative
  have lo : n * q.den ≤ q.num.natAbs := by
    have h := (le_div_iff₀ denPos).mp (show (n : Rat) ≤ (q.num.natAbs : Rat) / q.den by rwa [fraction])
    exact_mod_cast h
  have hi : q.num.natAbs < (n + 1) * q.den := by
    have hq : q < (n : Rat) + 1 := upper.trans (by linarith)
    have h := (div_lt_iff₀ denPos).mp (show (q.num.natAbs : Rat) / q.den < (n : Rat) + 1 by rwa [fraction])
    exact_mod_cast h
  have div : q.num.natAbs / q.den = n :=
    le_antisymm (by have h := (Nat.div_lt_iff_lt_mul q.den_pos).mpr hi; omega)
      ((Nat.le_div_iff_mul_le q.den_pos).mpr lo)
  have numerator : (q.num.natAbs : Rat) < ((n : Rat) + 1 / 2) * q.den :=
    (div_lt_iff₀ denPos).mp (by rwa [fraction])
  have decompose := Nat.mod_add_div q.num.natAbs q.den
  rw [div] at decompose
  have castDecompose : ((q.num.natAbs % q.den : Nat) : Rat) + q.den * (n : Rat) =
      (q.num.natAbs : Rat) := by exact_mod_cast decompose
  have remainder : 2 * (q.num.natAbs % q.den) < q.den := by
    have h : (2 : Rat) * ((q.num.natAbs % q.den : Nat) : Rat) < q.den := by
      linarith only [numerator, castDecompose]
    exact_mod_cast h
  rw [roundRat_formula, div]
  simp [not_lt_of_ge (Nat.le_of_lt remainder), Nat.ne_of_lt remainder]

private abbrev ulp := FP.pow2 100
private abbrev mantissa : Nat := 16776192
private abbrev score := (mantissa : Rat) * ulp

private theorem round_score (q : Rat) (lo : 0 ≤ q) (hi : q ≤ 16) :
    FP.round .fp32 .ieeeValue (score + q) = scaledHDScore := by
  have baseLower : FP.pow2 123 ≤ score := by decide +kernel
  have baseUpper : score + 16 < FP.pow2 124 := by decide +kernel
  have lower : FP.pow2 123 ≤ score + q := baseLower.trans (by linarith)
  have upper : score + q < FP.pow2 124 := (show score + q ≤ score + 16 by linarith).trans_lt baseUpper
  have positive := (FP.BitValueLaws.pow2_pos 123).trans_le lower
  rw [round_nonnegative _ positive.le, if_neg (ne_of_gt positive), binade_step _ lower upper]
  have mlo : (mantissa : Rat) ≤ (score + q) / ulp :=
    (le_div_iff₀ (FP.BitValueLaws.pow2_pos 100)).mpr (by change score ≤ score + q; linarith)
  have margin : (16 : Rat) < (1 / 2) * ulp := by decide +kernel
  have mhi : (score + q) / ulp < (mantissa : Rat) + (1 : Rat) / 2 := by
    apply (div_lt_iff₀ (FP.BitValueLaws.pow2_pos 100)).mpr
    change score + q < ((mantissa : Rat) + 1 / 2) * ulp
    rw [add_mul]
    change score + q < score + (1 / 2) * ulp
    simpa only [add_comm] using add_lt_add_left (hi.trans_lt margin) score
  rw [round_close _ _ mlo mhi]
  decide +kernel

private theorem encoded_log_range (x : ℝ) :
    ∃ q : Rat, 0 ≤ q ∧ q ≤ 16 ∧ (encode x).decode = .finite Bool.false q := by
  obtain ⟨bits, encoded⟩ : ∃ n : Fin 0x41000001, encode x = FP.Value.ofBits .fp32 n.val := by
    unfold encode
    exact ⟨_, rfl⟩
  let w := FP.Value.ofBits .fp32 bits.val
  have raw : w.raw = bits.val := by
    change bits.val % 4294967296 = bits.val
    exact Nat.mod_eq_of_lt (by have := bits.isLt; omega)
  have sign : w.sign = Bool.false := by
    simp only [FP.Value.sign, raw, FP.Format.fractionBits]
    have h : bits.val / 2147483648 = 0 := by have := bits.isLt; omega
    simp only [show 2 ^ (23 + 8) = 2147483648 by decide, h]
    rfl
  have expBound : w.exponent ≤ 130 := by
    simp only [FP.Value.exponent, raw, FP.Format.fractionBits]
    have h := bits.isLt
    norm_num
    omega
  have fractionBound : w.fraction < 8388608 := by
    unfold FP.Value.fraction
    exact Nat.mod_lt _ (by decide)
  let significand := if w.exponent = 0 then w.fraction else 8388608 + w.fraction
  let scale : Int := (if w.exponent = 0 then -126 else (w.exponent : Int) - 127) - 23
  have sigBound : significand ≤ 16777216 := by
    dsimp only [significand]
    split <;> omega
  have scaleBound : scale ≤ -20 := by
    dsimp only [scale]
    split <;> omega
  have scaleLe := pow2_mono scaleBound
  refine ⟨(significand : Rat) * FP.pow2 scale, mul_nonneg (by positivity) (FP.BitValueLaws.pow2_pos _).le, ?_, ?_⟩
  · calc
      _ ≤ (16777216 : Rat) * FP.pow2 (-20) :=
        mul_le_mul (by exact_mod_cast sigBound) scaleLe (FP.BitValueLaws.pow2_pos _).le (by norm_num)
      _ = 16 := by decide +kernel
  · rw [encoded]
    change w.decode = _
    unfold FP.Value.decode
    simp only [show w.exponent ≠ 255 by omega, beq_iff_eq, if_false, sign, FP.Format.fractionBits]
    rfl

theorem added_log (x : ℝ) : FP.add .ieeeValue scaledHDScore (encode x) = scaledHDScore := by
  obtain ⟨q, lo, hi, decoded⟩ := encoded_log_range x
  have peak : (FP.prepare .ieeeValue scaledHDScore).decode = .finite Bool.false score := by decide +kernel
  rw [FP.add, peak, show FP.prepare .ieeeValue (encode x) = encode x from rfl, decoded]
  change FP.round .fp32 .ieeeValue (score + q)
    (if score == 0 && q == 0 && Bool.false == Bool.false then Bool.false else Bool.false) = scaledHDScore
  rw [ite_self]
  exact round_score q lo hi

theorem normalizer (row : Fin 128) : logSumExp row = scaledHDScore := by
  simp only [logSumExp, added_log]

theorem sub_normalizer (i : Nat) (row : Fin 128) :
    FP.sub .ieeeValue (newCausalHDWord i) (logSumExp row) =
      if causalOff i then negativeInfinity else zero32 := by
  rw [normalizer]
  unfold newCausalHDWord
  split <;> decide +kernel

#axiomsClean normalizer
#axiomsClean sub_normalizer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateLogNormalizerWords
