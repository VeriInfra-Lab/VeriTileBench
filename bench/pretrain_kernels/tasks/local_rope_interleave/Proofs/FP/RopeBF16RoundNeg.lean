import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.RopeBF16BitNeg
import VeriTile.Triton.Float.BitValueRoundClassification
import bench.bug_detection.tasks.ben_rope_complex.Proofs.FP.RoundingNegation

namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP
open VeriTile.Triton.Random.RoundBridge (roundRat roundRat_formula)
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

private def packBF16 (s : Bool) (step : Int) (r : Nat) : Value .bf16 :=
  let carry := r≥256
  let sig := if carry then r/2 else r
  let exponent := step+7+(if carry then 1 else 0)
  if exponent>127 then Value.infinity .bf16 s
  else if sig<128 then Value.ofBits .bf16 ((if s then 32768 else 0)+sig)
  else Value.ofBits .bf16 ((if s then 32768 else 0)+(exponent+127).toNat*128+sig-128)

private theorem pack_flip (s : Bool) (step : Int) (r : Nat)
    (floor : -126≤step+7) (bound : r≤256) :
    (packBF16 s step r).neg=packBF16 (!s) step r := by
  let sig := if r≥256 then r/2 else r
  let e := step+7+(if r≥256 then 1 else 0)
  have sigBound : sig<256 := by unfold sig; split <;> omega
  have eBound : -126≤e := by unfold e; split <;> omega
  unfold packBF16
  dsimp only
  by_cases big : e>127
  · rw [if_pos big,if_pos big]
    exact neg_infinity s
  · rw [if_neg big,if_neg big]
    by_cases small : sig<128
    · rw [if_pos small,if_pos small]
      exact neg_encoding sig (by omega) s
    · rw [if_neg small,if_neg small]
      have exp : 1≤(e+127).toNat ∧ (e+127).toNat≤254 := by omega
      have payload : (e+127).toNat*128+sig-128<32768 := by omega
      have lhs : (if s then 32768 else 0)+(e+127).toNat*128+sig-128 =
          (if s then 32768 else 0)+((e+127).toNat*128+sig-128) := by omega
      have rhs : (if !s then 32768 else 0)+(e+127).toNat*128+sig-128 =
          (if !s then 32768 else 0)+((e+127).toNat*128+sig-128) := by omega
      rw [lhs,rhs]
      exact neg_encoding _ payload s

private def roundMagnitudeAtStep (q : Rat) : Nat :=
  roundMagnitudeImpl .nearestEven false
    (q / FP.pow2 (FP.BitValueRoundClassification.roundStep .bf16 q))

private theorem nearest_magnitude (q : Rat) :
    roundMagnitudeImpl .nearestEven false q = roundRat q := by
  rw [roundRat_formula]
  rfl

private theorem round_layout (q : Rat) (s : Bool) (nonzero : q ≠ 0) :
    FP.round .bf16 .ieeeValue q s =
      packBF16 (decide (q<0)) (FP.BitValueRoundClassification.roundStep .bf16 q.abs)
        (roundMagnitudeAtStep q.abs) := by
  simp only [FP.round,beq_iff_eq,nonzero,if_false,FP.Config.ieeeValue,FP.Format.fractionBits,
    Nat.reduceAdd,Nat.reducePow,
    VeriTile.Triton.FP.RopeComplex.round_magnitude_sign,Bool.false_eq_true,
    roundMagnitudeAtStep,FP.BitValueRoundClassification.roundStep,packBF16,decide_eq_true_eq]
  rfl

theorem round_flip (q : Rat) (zeroSign : Bool) :
    FP.round .bf16 .ieeeValue (-q) (!zeroSign) = (FP.round .bf16 .ieeeValue q zeroSign).neg := by
  by_cases zero : q=0
  · simp only [zero,_root_.neg_zero,FP.round,beq_self_eq_true,if_true,neg_zero]
  · rw [round_layout _ _ (neg_ne_zero.mpr zero),round_layout _ _ zero,Rat.abs_neg,
      VeriTile.Triton.FP.RopeComplex.signs_neg _ zero]
    apply Eq.symm
    apply pack_flip
    · exact FP.BitValueRoundClassification.roundStep_lower .bf16 q.abs
    · unfold roundMagnitudeAtStep
      rw [nearest_magnitude]
      exact FP.BitValueRoundClassification.significand_upper .bf16 q.abs Rat.abs_nonneg

#axiomsClean round_flip
end
end VeriTile.Triton.FP.RopeLayout.Interleave
