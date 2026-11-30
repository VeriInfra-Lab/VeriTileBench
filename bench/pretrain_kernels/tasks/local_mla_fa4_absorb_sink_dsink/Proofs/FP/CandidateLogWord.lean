import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateRowWords
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import VeriTile.Triton.Float.BitValueRoundClassification

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.Random.RoundBridge (round_nonnegative packRounded roundStep roundRat)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (countWord)

noncomputable section

private abbrev scoreValue := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore
set_option maxRecDepth 16000
set_option maxHeartbeats 10500000

/-- The encodings of all nonnegative FP32 words through eight, including the endpoints. -/
private abbrev Encoding := Fin 0x41000001

private def distance (x : ℝ) (i : Encoding) : ℝ :=
  |x - (((FP.Value.ofBits .fp32 i.val).toRat?.getD 0 : Rat) : ℝ)|

private theorem nearest (x : ℝ) :
    ∃ i : Encoding, (∀ j, distance x i ≤ distance x j) ∧
      ∀ j, distance x i = distance x j → i.val % 2 ≤ j.val % 2 := by
  classical
  obtain ⟨closest, _, minimum⟩ := Finset.exists_min_image (Finset.univ : Finset Encoding)
    (distance x) ⟨0, Finset.mem_univ _⟩
  let tied := (Finset.univ : Finset Encoding).filter (fun i => distance x i = distance x closest)
  have found : tied.Nonempty := ⟨closest, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨choice, member, even⟩ := Finset.exists_min_image tied (fun i => i.val % 2) found
  have equidistant := (Finset.mem_filter.mp member).2
  refine ⟨choice, ?_, ?_⟩
  · intro j
    rw [equidistant]
    exact minimum j (Finset.mem_univ _)
  · intro j equal
    exact even j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, equal.symm.trans equidistant⟩)

/-- Nearest-even rounding of the exact logarithm on the used input interval.
The result is in [0, 8], whose endpoints are both representable. -/
def encode (x : ℝ) : FP.Value .fp32 :=
  FP.Value.ofBits .fp32 (Classical.choose (nearest x)).val

theorem log_range {q : Rat} (lower : 1 ≤ q) (upper : q ≤ 128) :
    0 ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ 8 := by
  have lowerReal : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast lower
  have upperReal : (q : ℝ) ≤ 128 := by exact_mod_cast upper
  have logTwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine ⟨Real.log_nonneg lowerReal, ?_⟩
  calc
    Real.log (q : ℝ) ≤ Real.log 128 := (Real.log_le_log_iff (by linarith) (by norm_num)).mpr upperReal
    _ = 7 * Real.log 2 := by rw [show (128 : ℝ) = 2 ^ (7 : Nat) by norm_num, Real.log_pow]; norm_num
    _ ≤ 8 := by linarith

/-- The candidate uses rounded FP32 logarithm and exact sign-bit negation. -/
def withLog (rest : Algebra Word) : Algebra Word :=
  { rest with unary := fun p op x =>
      match op with
      | .log =>
        match x.f32.toRat? with
        | some q => if 1 ≤ q ∧ q ≤ 128 then store32 (encode (Real.log (q : ℝ))) else rest.unary p op x
        | none => rest.unary p op x
      | .neg .real | .neg .fp32 => store32 x.f32.neg
      | _ => rest.unary p op x }

theorem log_count (rest : Algebra Word) (p : Option ComputeDType) (n : Fin 129) (positive : 0 < n.val) :
    (withLog rest).unary p .log (store32 (countWord n.val)) =
      store32 (encode (Real.log (n.val : ℝ))) := by
  have checked : ∀ k : Fin 129, (countWord k.val).toRat? = some (k.val : Rat) := by decide +kernel
  have inRange : (1 : Rat) ≤ (n.val : Rat) ∧ (n.val : Rat) ≤ 128 := by
    exact ⟨by exact_mod_cast Nat.succ_le_of_lt positive, by exact_mod_cast Nat.le_of_lt_succ n.isLt⟩
  change (match (countWord n.val).toRat? with
      | some q => if 1 ≤ q ∧ q ≤ 128 then store32 (encode (Real.log (q : ℝ)))
        else rest.unary p .log (store32 (countWord n.val))
      | none => rest.unary p .log (store32 (countWord n.val))) = _
  rw [checked n]
  simp only [if_pos inRange, Rat.cast_natCast]

private theorem sign_of_bits (n : Nat) (bound : n < 0x80000000) :
    (FP.Value.ofBits .fp32 n).sign = Bool.false := by
  simp only [FP.Value.sign, FP.Value.raw, FP.Value.ofBits, BitVec.toNat_ofNat,
    FP.Format.width, FP.Format.fractionBits]
  norm_num
  omega

private theorem encode_decode (x : ℝ) : ∃ q : Rat, 0 ≤ q ∧ (encode x).decode = .finite Bool.false q := by
  let bits := (Classical.choose (nearest x)).val
  have fit : bits < 0x41000001 := (Classical.choose (nearest x)).isLt
  have sign : (encode x).sign = Bool.false := sign_of_bits bits (by omega)
  have exp : (encode x).exponent ≠ 255 := by
    change (FP.Value.ofBits .fp32 bits).exponent ≠ 255
    simp only [FP.Value.exponent, FP.Value.raw, FP.Value.ofBits, BitVec.toNat_ofNat,
      FP.Format.width, FP.Format.fractionBits]
    norm_num
    rw [Nat.mod_eq_of_lt (by omega : bits < 4294967296)]
    omega
  unfold FP.Value.decode
  simp only [exp, beq_iff_eq, if_false, sign]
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

#axiomsClean nearest
#axiomsClean log_range
#axiomsClean log_count
#axiomsClean lse_sign
#axiomsClean lse_not_nan
#axiomsClean sink_shift

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord
