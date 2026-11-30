import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.RopeBF16Quantum
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP
open VeriTile.Triton.Random.RoundBridge (roundRat roundRat_formula)
noncomputable section
set_option maxHeartbeats 9000000

private theorem roundRat_at_least_one (q : Rat) (h : 1≤q) : 0<roundRat q := by
  have num : (q.num.natAbs : Int)=q.num := by
    rw [Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr (by linarith))]
  have ratio : (q.num.natAbs : Rat)/q.den = q := by
    rw [← Int.cast_natCast,num,Rat.num_div_den]
  have enough : q.den ≤ q.num.natAbs := by
    rw [← ratio] at h
    have ratInequality := (le_div_iff₀ (by exact_mod_cast q.den_pos : 0 < (q.den : Rat))).mp h
    rw [one_mul] at ratInequality
    exact_mod_cast ratInequality
  have divided : 0 < q.num.natAbs/q.den := Nat.div_pos enough q.den_pos
  rw [roundRat_formula]
  dsimp only
  split <;> omega

private def packedWord (negative : Prop) [Decidable negative] (step : Int) (r : Nat) : Value .bf16 :=
  let carry := r ≥ 256
  let sig := if carry then r/2 else r
  let exponent := step+7+(if carry then 1 else 0)
  if exponent > 127 then .infinity .bf16 (decide negative)
  else if sig < 128 then .ofBits .bf16 ((if negative then 32768 else 0) + sig)
  else .ofBits .bf16 ((if negative then 32768 else 0) + (exponent+127).toNat*128+sig-128)

private theorem round_with_pack (q : Rat) (signedZero : Bool) (nonzero : q ≠ 0) :
    let step := FP.BitValueRoundClassification.roundStep .bf16 q.abs
    FP.round .bf16 .ieeeValue q signedZero =
      packedWord (q<0) step (roundRat (q.abs / FP.pow2 step)) := by
  dsimp only
  rw [roundRat_formula]
  unfold FP.round packedWord FP.BitValueRoundClassification.roundStep
  simp only [beq_iff_eq, if_neg nonzero]
  rfl

private theorem encoding_nonzero (v : Nat) (positive : 0<v) (bounded : v<32768) (negative : Prop)
    [Decidable negative] :
    (Value.ofBits .bf16 ((if negative then 32768 else 0)+v)).raw % 32768 ≠ 0 := by
  have hv : (if negative then 32768 else 0)+v<65536 := by split <;> omega
  simp only [Value.raw,Value.ofBits,BitVec.toNat_ofNat,Format.width,Format.fractionBits]
  norm_num only [Nat.reduceAdd,Nat.reducePow]
  rw [Nat.mod_eq_of_lt hv]
  split <;> omega

private theorem packed_nonzero (negative : Prop) [Decidable negative] (step : Int) (r : Nat)
    (stepBound : -126≤step+7) (rPositive : 0<r) (rBound : r≤256) :
    (packedWord negative step r).raw % 32768 ≠ 0 := by
  let sig := if r≥256 then r/2 else r
  let nextExponent := step+7+(if r≥256 then 1 else 0)
  have sigBounds : 0<sig ∧ sig<256 := by unfold sig; split <;> omega
  have exponentBound : -126≤nextExponent := by unfold nextExponent; split <;> omega
  change (if nextExponent>127 then Value.infinity .bf16 (decide negative)
    else if sig<128 then Value.ofBits .bf16 ((if negative then 32768 else 0)+sig)
    else Value.ofBits .bf16 ((if negative then 32768 else 0)+(nextExponent+127).toNat*128+sig-128)).raw % 32768 ≠ 0
  by_cases tooHigh : nextExponent>127
  · rw [if_pos tooHigh]
    by_cases hn : negative
    · simp only [hn,decide_true]
      decide +kernel
    · simp only [hn,decide_false]
      decide +kernel
  rw [if_neg tooHigh]
  by_cases tiny : sig<128
  · rw [if_pos tiny]
    exact encoding_nonzero sig sigBounds.1 (by omega) negative
  · rw [if_neg tiny]
    have normalized : 1≤(nextExponent+127).toNat ∧ (nextExponent+127).toNat≤254 := by omega
    rw [Nat.add_assoc, Nat.add_sub_assoc (by omega : 128 ≤ (nextExponent+127).toNat*128+sig)]
    exact encoding_nonzero _ (by omega) (by omega) negative

theorem round_at_quantum_neq_zero (q : Rat) (separated : quantum ≤ q.abs) (z sign : Bool) :
    FP.round .bf16 .ieeeValue q z ≠ Value.zero .bf16 sign := by
  intro zero
  have nonzero : q≠0 := by
    intro eq
    have := quantum_pos
    rw [eq] at separated
    change quantum ≤ 0 at separated
    exact quantum_pos.not_ge separated
  let step := FP.BitValueRoundClassification.roundStep .bf16 q.abs
  let n := roundRat (q.abs / FP.pow2 step)
  have stepBound : -126≤step+7 :=
    FP.BitValueRoundClassification.roundStep_lower .bf16 q.abs
  have rpos : 0<n := roundRat_at_least_one _ (scaled_at_least_one _ separated)
  have hi : n≤256 := FP.BitValueRoundClassification.significand_upper .bf16 q.abs Rat.abs_nonneg
  have separatedRaw := packed_nonzero (q<0) step n stepBound rpos hi
  have pack : FP.round .bf16 .ieeeValue q z = packedWord (q<0) step n := round_with_pack q z nonzero
  rw [← pack,zero] at separatedRaw
  exact separatedRaw (by cases sign <;> decide +kernel)

#axiomsClean round_at_quantum_neq_zero
end
end VeriTile.Triton.FP.RopeLayout.Gradient
