import VeriTile.Triton.Float.BitValueRoundClassification
import VeriTile.Triton.Float.CastExact.SameFormat
import VeriTile.Triton.Float.ScalarOpsLaws

namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP
open VeriTile.Triton.Random.RoundBridge
noncomputable section
set_option maxHeartbeats 7000000

def quantum : Rat := FP.pow2 (-133)

theorem quantum_pos : 0 < quantum := VeriTile.Triton.FP.BitValueLaws.pow2_pos _

/-- BF16 subnormal and normal finite words lie on the same exact integer lattice. -/
theorem decode_lattice (x : Value .bf16) (negative : Bool) (q : Rat)
    (h : x.decode=.finite negative q) : ∃ units : Nat, q = (units : Rat)*quantum := by
  unfold Value.decode at h
  dsimp only at h
  split at h
  · split at h <;> contradiction
  · by_cases tiny : x.exponent=0
    · simp only [tiny,beq_self_eq_true,if_true,Format.fractionBits] at h
      injection h with sign mag
      refine ⟨x.fraction, ?_⟩
      change q = (x.fraction : Rat)*FP.pow2 (-133)
      simpa only [Rat.ofInt_eq_cast,Int.cast_natCast] using mag.symm
    · have notZero : (x.exponent == 0)=Bool.false := by
        cases hEq : (x.exponent == 0)
        · rfl
        · exact (tiny (beq_iff_eq.mp hEq)).elim
      simp only [notZero,if_false,Format.fractionBits] at h
      injection h with sign mag
      have positiveExp : 1≤x.exponent := Nat.one_le_iff_ne_zero.mpr tiny
      refine ⟨(128+x.fraction)*2^(x.exponent-1), ?_⟩
      rw [← mag]
      change ((128 + x.fraction : Nat) : Rat)*FP.pow2 ((x.exponent:Int)-127-7) =
        (((128+x.fraction)*2^(x.exponent-1) : Nat) : Rat)*FP.pow2 (-133)
      have e : (x.exponent:Int)-127-7 = ((x.exponent-1 : Nat) : Int) + (-133) := by omega
      rw [e,pow2_eq_zpow,pow2_eq_zpow,zpow_add₀ (by norm_num : (2:Rat)≠0),zpow_natCast]
      push_cast
      ring

private theorem ratio_of_positive (q : Rat) (hq : 0 < q) :
    (q.num.natAbs : Rat) / q.den = q := by
  have hn : (q.num.natAbs : Int)=q.num := by
    rw [Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hq.le)]
  rw [← Int.cast_natCast,hn,Rat.num_div_den]

private theorem estimate_lower (q : Rat) (hq : 0 < q) :
    FP.pow2 ((q.num.natAbs.log2 : Int) - q.den.log2 - 1) ≤ q := by
  have hn : q.num.natAbs ≠ 0 := by
    intro z
    have zero : 0 = q := by simpa [z] using ratio_of_positive q hq
    exact hq.ne zero
  have belowNum : (2 : Rat)^q.num.natAbs.log2 ≤ q.num.natAbs := by
    exact_mod_cast Nat.log2_self_le hn
  have overDen : (q.den : Rat) ≤ (2 : Rat)^(q.den.log2+1) := by
    exact_mod_cast (Nat.lt_log2_self (n := q.den)).le
  calc
    FP.pow2 ((q.num.natAbs.log2 : Int) - q.den.log2 - 1) =
        (2 : Rat)^q.num.natAbs.log2 / (2 : Rat)^(q.den.log2+1) := by
      rw [pow2_eq_zpow]
      rw [show (q.num.natAbs.log2 : Int) - q.den.log2 - 1 =
        (q.num.natAbs.log2 : Int) - ((q.den.log2+1 : Nat) : Int) by omega]
      rw [zpow_sub₀ (by norm_num : (2 : Rat) ≠ 0),zpow_natCast,zpow_natCast]
    _ ≤ (q.num.natAbs : Rat) / (2 : Rat)^(q.den.log2+1) :=
      div_le_div_of_nonneg_right belowNum (by positivity)
    _ ≤ (q.num.natAbs : Rat) / q.den :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast q.den_pos) overDen
    _ = q := ratio_of_positive q hq

/-- At or above the least subnormal, the algorithm scales the magnitude to
at least one before rounding its significand. -/
theorem scaled_at_least_one (q : Rat) (hq : quantum ≤ q) :
    1≤ q / FP.pow2 (FP.BitValueRoundClassification.roundStep .bf16 q) := by
  have qpos : 0<q := quantum_pos.trans_le hq
  let est : Int := (q.num.natAbs.log2 : Int) - q.den.log2
  let e : Int := if q < FP.pow2 est then est-1 else est
  have below : FP.pow2 e≤q := by
    dsimp only [e]
    split
    · exact estimate_lower q qpos
    · exact le_of_not_gt ‹¬ q < FP.pow2 est›
  have step : FP.BitValueRoundClassification.roundStep .bf16 q = max e (-126) - 7 := rfl
  apply (le_div_iff₀ (VeriTile.Triton.FP.BitValueLaws.pow2_pos _)).mpr
  rw [one_mul,step]
  by_cases lower : e≤-126
  · rw [max_eq_right lower]
    exact hq
  · rw [max_eq_left (by omega)]
    refine le_trans ?_ below
    simp only [pow2_eq_zpow]
    apply zpow_le_zpow_right₀ (by norm_num : (1:Rat)≤2)
    omega

#axiomsClean decode_lattice
#axiomsClean scaled_at_least_one
end
end VeriTile.Triton.FP.RopeLayout.Gradient
