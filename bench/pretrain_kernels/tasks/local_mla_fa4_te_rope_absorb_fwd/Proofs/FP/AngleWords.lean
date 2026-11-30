import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import VeriTile.Meta.StatementAudit

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16 plus16 minus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)

noncomputable section
set_option maxHeartbeats 20000000

/-- FP32 round-to-nearest values of the 32 powers appearing in the rotary angles. -/
private def powerBits : List Nat :=
  [0x3f800000, 0x3faab0d5, 0x3fe39ea9, 0x4017c496, 0x404a62c2, 0x4086f161, 0x40b3f300, 0x40eff755,
   0x41200000, 0x41555d0a, 0x418e432a, 0x41bdb5bc, 0x41fcfb72, 0x4228adb9, 0x4260efc0, 0x4295fa95,
   0x42c80000, 0x43055a26, 0x4331d3f4, 0x436d232b, 0x439e1d27, 0x43d2d927, 0x440c95d8, 0x443b793b,
   0x447a0000, 0x44a6b0b0, 0x44de48f1, 0x451435fb, 0x4545a471, 0x4583c7b8, 0x45afbb4e, 0x45ea5789]

private def bits (k : Fin 32) : Nat := powerBits[k.val]'(by exact k.isLt)

def power (k : Fin 32) : FP.Value .fp32 := FP.Value.ofBits .fp32 (bits k)

def powerExponent (k : Fin 32) : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue ((k.val : Rat) / 32)

private def rational (word : Nat) : Rat := ((FP.Value.ofBits .fp32 word).toRat?).getD 0

private def midpoint (a b : Nat) : Rat := (rational a + rational b) / 2

/-- Comparing positive rational midpoints raised to the 32nd power certifies
each nearest word using exact arithmetic throughout. -/
theorem power_midpoints : ∀ k : Fin 32,
    let w := bits k
    (midpoint (w - 1) w) ^ 32 < (10000 : Rat) ^ k.val ∧
      (10000 : Rat) ^ k.val < (midpoint w (w + 1)) ^ 32 := by
  decide +kernel

theorem query_zero_angles : ∀ k : Fin 32,
    FP.mul .ieeeValue zero32 (FP.div .ieeeValue one32 (power k)) = zero32 := by
  decide +kernel

theorem rotary_exponent : ∀ k : Fin 32,
    FP.div .ieeeValue (FP.mul .ieeeValue (FP.round .fp32 .ieeeValue (k.val : Rat))
        (FP.round .fp32 .ieeeValue 2)) (FP.round .fp32 .ieeeValue 64) = powerExponent k := by
  decide +kernel

theorem original_rotary_exponent : ∀ k : Fin 32,
    FP.div .ieeeValue (FP.round .fp32 .ieeeValue ((k.val : Rat) * 2))
      (FP.round .fp32 .ieeeValue 64) = powerExponent k := by
  decide +kernel

theorem dot_frequency_at_origin : ∀ k : Fin 32,
    FP.add .ieeeValue zero32 (FP.mul .ieeeValue (FP.div .ieeeValue one32 (power k)) zero32) = zero32 := by
  decide +kernel

#axiomsClean original_rotary_exponent
#axiomsClean dot_frequency_at_origin

/-- Only the angle zero is observed by the numerical separation witness. -/
def with_origin (rest : Algebra Word) : Algebra Word :=
  { rest with unary := fun precision operation value =>
      match operation with
      | .cos => if value.f32 = zero32 then store32 one32 else rest.unary precision operation value
      | .sin => if value.f32 = zero32 then store32 zero32 else rest.unary precision operation value
      | .neg .bf16 => store16 (FP.Value.neg value.bf)
      | _ => rest.unary precision operation value }

theorem cos_at_origin (rest : Algebra Word) (p : Option ComputeDType) :
    (FP.NonAbsorbWideScore.model (with_origin rest)).unary p .cos (store32 zero32) = store32 one32 := by
  change (if zero32 = zero32 then store32 one32 else rest.unary p .cos (store32 zero32)) = _
  rw [if_pos rfl]

theorem sin_at_origin (rest : Algebra Word) (p : Option ComputeDType) :
    (FP.NonAbsorbWideScore.model (with_origin rest)).unary p .sin (store32 zero32) = store32 zero32 := by
  change (if zero32 = zero32 then store32 zero32 else rest.unary p .sin (store32 zero32)) = _
  rw [if_pos rfl]

private theorem exponent_injective : ∀ a b : Fin 32, powerExponent a = powerExponent b → a = b := by
  decide +kernel

abbrev rotaryBase := FP.round .fp32 .ieeeValue 10000

/-- Preserve exact conversions and the power words used before the zero-angle
readback. Trigonometric operations at other arguments retain the supplied profile. -/
def profile (rest : Algebra Word) : Algebra Word := by
  classical
  let origin := with_origin rest
  exact { origin with
    literal := fun p d x =>
      if x = 10000.0 then store32 rotaryBase
      else if x = 64.0 then store32 (FP.round .fp32 .ieeeValue 64)
      else if x = 2.0 then store32 (FP.round .fp32 .ieeeValue 2)
      else origin.literal p d x
    binary := fun p d op a b =>
      if op = .pow ∧ a.f32 = rotaryBase then
        if h : ∃ k, powerExponent k = b.f32 then store32 (power (Classical.choose h))
        else origin.binary p d op a b
      else origin.binary p d op a b
    fromInt := fun _ x => store32 (FP.round .fp32 .ieeeValue (x : Rat))
    fromNat := fun _ x => store32 (FP.round .fp32 .ieeeValue (x : Rat)) }

open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords
  (withKeyWidth keyWidth)

/-- The rotary literals and the normalization width occupy distinct values. -/
theorem width_profile (rest : Algebra Word) :
    withKeyWidth (profile (withKeyWidth rest)) = profile (withKeyWidth rest) := by
  unfold profile with_origin withKeyWidth
  congr
  funext p d x
  split
  · rename_i width
    subst x
    norm_num
  · rfl

#axiomsClean width_profile

open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)

theorem cast_same (rest : Algebra Word) (p : Option ComputeDType) (dtype : FloatDType) (value : Word) :
    (model rest).cast p dtype dtype value = value :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_same
    (FP.NonAbsorbWideScore.arithmetic rest) p dtype value

#axiomsClean cast_same

theorem negate_positive_zero (rest : Algebra Word) :
    (model (witnessRest (profile rest))).unary none (.neg .bf16) (store16 plus16) = store16 minus16 := by
  change store16 (FP.Value.neg plus16) = store16 minus16
  exact congrArg store16 (by decide +kernel)

#axiomsClean negate_positive_zero

theorem literal_two (rest : Algebra Word) (p : Option ComputeDType) :
    (model (witnessRest (profile rest))).literal p .real 2.0 =
      store32 (FP.round .fp32 .ieeeValue 2) := by
  simp [model, FP.NonAbsorbWideScore.arithmetic, FP.NonAbsorbWideScore.elementary,
    FP.NonAbsorbWideScore.literals, witnessRest, profile, with_origin,
    FP.FA4MLA.arithmetic, FP.FA4MLA.elementary,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FP.PermuteProbabilityPair.model, FP.PermutePair.profile] <;> norm_num

theorem literal_sixty_four (rest : Algebra Word) (p : Option ComputeDType) :
    (model (witnessRest (profile rest))).literal p .real 64.0 =
      store32 (FP.round .fp32 .ieeeValue 64) := by
  simp [model, FP.NonAbsorbWideScore.arithmetic, FP.NonAbsorbWideScore.elementary,
    FP.NonAbsorbWideScore.literals, witnessRest, profile, with_origin,
    FP.FA4MLA.arithmetic, FP.FA4MLA.elementary,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FP.PermuteProbabilityPair.model, FP.PermutePair.profile] <;> norm_num

theorem literal_base (rest : Algebra Word) (p : Option ComputeDType) :
    (model (witnessRest (profile rest))).literal p .real 10000.0 = store32 rotaryBase := by
  simp [model, FP.NonAbsorbWideScore.arithmetic, FP.NonAbsorbWideScore.elementary,
    FP.NonAbsorbWideScore.literals, witnessRest, profile, with_origin,
    FP.FA4MLA.arithmetic, FP.FA4MLA.elementary,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FP.PermuteProbabilityPair.model, FP.PermutePair.profile] <;> norm_num

#axiomsClean literal_two
#axiomsClean literal_sixty_four
#axiomsClean literal_base

theorem power_at_exponent (rest : Algebra Word) (p : Option ComputeDType) (k : Fin 32) :
    (FP.NonAbsorbWideScore.model (profile rest)).binary p .real .pow
      (store32 rotaryBase) (store32 (powerExponent k)) = store32 (power k) := by
  classical
  change (if Binary.pow = .pow ∧ rotaryBase = rotaryBase then
      if h : ∃ i, powerExponent i = powerExponent k then store32 (power (Classical.choose h))
      else (with_origin rest).binary p .real .pow (store32 rotaryBase) (store32 (powerExponent k))
    else (with_origin rest).binary p .real .pow (store32 rotaryBase) (store32 (powerExponent k))) = _
  rw [if_pos ⟨rfl,rfl⟩]
  let h : ∃ i, powerExponent i = powerExponent k := ⟨k,rfl⟩
  rw [dif_pos h]
  rw [exponent_injective _ _ (Classical.choose_spec h)]

#axiomsClean power_at_exponent

#axiomsClean power_midpoints
#axiomsClean query_zero_angles
#axiomsClean rotary_exponent
#axiomsClean cos_at_origin
#axiomsClean sin_at_origin

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords
