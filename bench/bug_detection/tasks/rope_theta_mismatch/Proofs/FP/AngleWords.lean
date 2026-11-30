import bench.bug_detection.tasks.rope_theta_mismatch.Proofs.FP.AngleSafety

namespace VeriTile.Triton.FP.RotaryAngle
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RotaryPair (Carrier lit doubleRound operate64 toSingle inputAt bfZero bfOne)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem scalar_literal (rest : Algebra Carrier) (p : Option ComputeDType) (x : ℝ)
    (notNewTheta : x ≠ 1000000) :
    (model rest).literal p .real x = (RotaryPair.model rest).literal p .real x := by
  simp only [model,notNewTheta,if_false]

theorem literal_million (rest : Algebra Carrier) :
    (model rest).literal (some .fp64) .real (1000000.0 : ℝ) = .df (doubleRound 1000000) := by
  rw [show (1000000.0 : ℝ) = 1000000 by norm_num]
  simp only [model,if_pos rfl,lit,Int.cast_ofNat,if_true]

theorem literal_tenthousand (rest : Algebra Carrier) :
    (model rest).literal (some .fp64) .real (10000.0 : ℝ) = .df (doubleRound 10000) := by
  rw [scalar_literal rest _ _ (by norm_num), RotaryPair.literal_theta]
  rfl

theorem literal_minus_two (rest : Algebra Carrier) :
    (model rest).literal (some .fp64) .real (-2.0 : ℝ) = .df (doubleRound (-2)) := by
  rw [scalar_literal rest _ _ (by norm_num), RotaryPair.literal_multiplier]
  rfl

theorem literal_128 (rest : Algebra Carrier) :
    (model rest).literal (some .fp64) .real (128.0 : ℝ) = .df (doubleRound 128) := by
  rw [scalar_literal rest _ _ (by norm_num), RotaryPair.literal_width]
  rfl

theorem fp64_arithmetic (rest : Algebra Carrier) (op : Binary) (notPower : op≠.pow)
    (a b word : FP.Decoded) (result : operate64 op a b = some word) :
    (model rest).binary (some .fp64) .real op (.df a) (.df b) = .df word := by
  simp only [model,notPower,false_and,if_false]
  exact RotaryPair.df_test rest op a b word result

theorem fp64_power (rest : Algebra Carrier) (a b word : FP.Decoded)
    (result : powerWords a b = some word) :
    (model rest).binary (some .fp64) .real .pow (.df a) (.df b) = .df word := by
  change ((powerWords a b).map Carrier.df).getD
    ((RotaryPair.model rest).binary (some .fp64) .real .pow (.df a) (.df b)) = _
  rw [result]
  rfl

theorem lift_channel (rest : Algebra Carrier) (n : Nat) :
    (model rest).cast (some .fp64) .real .real ((model rest).fromNat (some .fp32) n) =
      .df (RotaryPair.sfLiteral n).decode := by
  change (RotaryPair.model rest).cast (some .fp64) .real .real
      ((RotaryPair.model rest).fromNat (some .fp32) n) = _
  rw [RotaryPair.from_nat,RotaryPair.scalar_const_cast]

theorem from_nat (rest : Algebra Carrier) (n : Nat) :
    (model rest).fromNat (some .fp32) n = .sf (RotaryPair.sfLiteral n) := RotaryPair.from_nat rest n

theorem cast_real (rest : Algebra Carrier) (a : FP.Value .fp32) :
    (model rest).cast (some .fp32) .real .real (.sf a) = .sf a := RotaryPair.sf_cast rest a

theorem cast_double (rest : Algebra Carrier) (a : FP.Decoded) :
    (model rest).cast (some .fp32) .real .real (.df a) = .sf (toSingle (.df a)) := RotaryPair.df_cast rest a

theorem cast_bf (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (.sf a) = .bf (FP.cast .bf16 .ieeeValue a) := RotaryPair.narrow rest p a

theorem cast_bf_identity (rest : Algebra Carrier) (a : FP.Value .bf16) :
    (model rest).cast none .bf16 .bf16 (.bf a) = .bf a := RotaryPair.same_format rest none a

theorem widen_bf (rest : Algebra Carrier) (a : FP.Value .bf16) :
    (model rest).cast (some .fp32) .bf16 .real (.bf a) = .sf (FP.cast .fp32 .ieeeValue a) := RotaryPair.widen rest a

theorem cast_half (rest : Algebra Carrier) (a : FP.Value .fp32) :
    (model rest).cast (some .fp32) .real .fp16 (.sf a) = .sf (VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph.asHalf a) := rfl

theorem widen_half (rest : Algebra Carrier) (a : FP.Value .fp32) :
    (model rest).cast (some .fp32) .fp16 .real (.sf a) = .sf a := rfl

theorem multiply (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .mul (.sf a) (.sf b) = .sf (FP.mul .ieeeValue a b) :=
  RotaryPair.sf_mul rest a b

theorem mul_bf (rest : Algebra Carrier) (a b : FP.Value .bf16) :
    (model rest).binary none .bf16 .mul (.bf a) (.bf b) = .bf (FP.mul .ieeeValue a b) :=
  RotaryPair.bf_mul rest a b

theorem add_bf (rest : Algebra Carrier) (a b : FP.Value .bf16) :
    (model rest).binary none .bf16 .add (.bf a) (.bf b) = .bf (FP.add .ieeeValue a b) :=
  RotaryPair.bf_add rest a b

theorem neg_bf (rest : Algebra Carrier) (a : FP.Value .bf16) :
    (model rest).unary none (.neg .bf16) (.bf a) = .bf a.neg := RotaryPair.bf_neg rest a

theorem exponent_half (rest : Algebra Carrier) :
    scaledExponent (model rest) 32 = .df (doubleRound (-1/2)) := by
  unfold scaledExponent
  rw [show 32%64=32 by decide, literal_minus_two, lift_channel, literal_128]
  have prod : operate64 .mul (doubleRound (-2)) (RotaryPair.sfLiteral 32).decode =
      some (doubleRound (-64)) := by decide +kernel
  have quotient : operate64 .div (doubleRound (-64)) (doubleRound 128) =
      some (doubleRound (-1/2)) := by decide +kernel
  rw [fp64_arithmetic rest .mul (by decide) _ _ _ prod,
      fp64_arithmetic rest .div (by decide) _ _ _ quotient]

theorem exponent_quarter (rest : Algebra Carrier) :
    scaledExponent (model rest) 16 = .df (doubleRound (-1/4)) := by
  unfold scaledExponent
  rw [show 16%64=16 by decide, literal_minus_two, lift_channel, literal_128]
  have prod : operate64 .mul (doubleRound (-2)) (RotaryPair.sfLiteral 16).decode =
      some (doubleRound (-32)) := by decide +kernel
  have quotient : operate64 .div (doubleRound (-32)) (doubleRound 128) =
      some (doubleRound (-1/4)) := by decide +kernel
  rw [fp64_arithmetic rest .mul (by decide) _ _ _ prod,
      fp64_arithmetic rest .div (by decide) _ _ _ quotient]

def frequency100 := FP.Value.ofBits .fp32 0x3c23d70a
def frequency1000 := FP.Value.ofBits .fp32 0x3a83126f
def frequency10 := FP.Value.ofBits .fp32 0x3dcccccd

theorem freq32_reference (rest : Algebra Carrier) (v : Variant)
    (variant : v=.reference ∨ v=.narrowFrequency) :
    frequency (model rest) v 32 = .sf
      (if v matches .narrowFrequency then FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue frequency100)
       else frequency100) := by
  have pow : powerWords (doubleRound 10000) (doubleRound (-1/2)) =
      some (doubleRound (1/100)) := by decide +kernel
  have word : toSingle (.df (doubleRound (1/100)))=frequency100 := by decide +kernel
  rcases variant with rfl | rfl
  all_goals
    have p := exponent_half rest
    simp only [frequency,theta]
    rw [p,literal_tenthousand,fp64_power rest _ _ _ pow,cast_double,word]
    first | rfl | rw [cast_bf,widen_bf]

theorem freq32_million (rest : Algebra Carrier) :
    frequency (model rest) .newTheta 32 = .sf frequency1000 := by
  have pow : powerWords (doubleRound 1000000) (doubleRound (-1/2)) =
      some (doubleRound (1/1000)) := by decide +kernel
  have word : toSingle (.df (doubleRound (1/1000)))=frequency1000 := by decide +kernel
  have p := exponent_half rest
  simp only [frequency,theta]
  rw [p,literal_million,fp64_power rest _ _ _ pow,cast_double,word]

theorem freq16 (rest : Algebra Carrier) (v : Variant) (variant : v=.reference ∨ v=.halfAngle) :
    frequency (model rest) v 16 = .sf frequency10 := by
  have pow : powerWords (doubleRound 10000) (doubleRound (-1/4)) =
      some (doubleRound (1/10)) := by decide +kernel
  have word : toSingle (.df (doubleRound (1/10)))=frequency10 := by decide +kernel
  rcases variant with rfl | rfl
  all_goals
    have p := exponent_quarter rest
    simp only [frequency,theta]
    rw [p,literal_tenthousand,fp64_power rest _ _ _ pow,cast_double,word]

theorem scalar_from_words (rest : Algebra Carrier) (v : Variant) (s : State Carrier) (sequence r j : Nat)
    (angle cosine sine : FP.Value .fp32) (x z output : FP.Value .bf16)
    (first : j<64)
    (phase_word : phase (model rest) v sequence r j = .sf angle)
    (rounded : trigWords angle=some (cosine,sine))
    (load_x : inputAt s r j=.bf x) (load_z : inputAt s r (j+64)=.bf z)
    (eval : FP.add .ieeeValue
      (FP.mul .ieeeValue x (FP.cast .bf16 .ieeeValue cosine))
      (FP.mul .ieeeValue z.neg (FP.cast .bf16 .ieeeValue sine))=output) :
    scalarResult (model rest) v sequence s r j = .bf output := by
  simp only [scalarResult,phase_word,cos_word rest angle cosine sine rounded,sin_word rest angle cosine sine rounded,
    cast_bf,first,if_true,load_x,load_z,cast_bf_identity,neg_bf,mul_bf,add_bf,eval]

#axiomsClean exponent_half
#axiomsClean exponent_quarter
#axiomsClean freq32_reference
#axiomsClean freq32_million
#axiomsClean freq16
#axiomsClean scalar_from_words
end
end VeriTile.Triton.FP.RotaryAngle
