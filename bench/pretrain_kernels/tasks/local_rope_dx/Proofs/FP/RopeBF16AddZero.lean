import bench.pretrain_kernels.tasks.local_rope_dx.Proofs.FP.RopeBF16RoundZero
namespace VeriTile.Triton.FP.RopeLayout.Gradient
open VeriTile Triton FP
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

abbrev bfAdd := @FP.add .bf16 .ieeeValue
abbrev zero := Value.zero .bf16 Bool.false
abbrev negativeZero := Value.zero .bf16 Bool.true

private theorem zero_decode : zero.decode = .finite Bool.false 0 := by decide +kernel
private theorem negative_zero_decode : negativeZero.decode = .finite Bool.true 0 := by decide +kernel

private theorem decode_negative_zero (x : Value .bf16) (hx : x.decode = .finite Bool.true 0) :
    x=negativeZero := by
  have round := FP.BitValueLaws.round_of_decode_finite x Bool.true 0 hx
  simpa [FP.round] using round.symm

private theorem add_zero_ignores_sign (q : Rat) (qn : q≠0) (s t : Bool) :
    FP.round .bf16 .ieeeValue q s = FP.round .bf16 .ieeeValue q t := by
  simp only [FP.round,beq_iff_eq,if_neg qn]

/-- Positive zero only normalizes negative zero and the NaN payload. -/
theorem add_positive_zero (x : Value .bf16) :
    bfAdd zero x = if x.isNaN then .qNaN .bf16 else if x=negativeZero then zero else x := by
  cases h : x.decode with
  | nan s quiet payload =>
    have xn := FP.CastExact.isNaN_of_decode_nan x s quiet payload h
    simp [bfAdd,FP.add,h,zero_decode,xn]
  | infinity s =>
    have xn := FP.CastExact.isNaN_of_decode_infinity x s h
    have xi := FP.CastExact.eq_infinity_of_decode x s h
    have nz : x≠negativeZero := by intro eq; rw [eq,negative_zero_decode] at h; cases h
    simp only [bfAdd,FP.add,FP.CastExact.prepare_ieee,h,zero_decode,xn,Bool.false_eq_true,if_false,if_neg nz]
    exact xi.symm
  | finite sx m =>
    have xn := FP.CastExact.isNaN_of_decode_finite x sx m h
    have decoded := FP.BitValueLaws.round_of_decode_finite x sx m h
    cases sx
    · have nz : x≠negativeZero := by intro eq; rw [eq,negative_zero_decode] at h; cases h
      simp only [bfAdd,FP.add,FP.CastExact.prepare_ieee,zero_decode,h,xn,if_false,nz]
      change FP.round .bf16 .ieeeValue (0+m)
        (if 0 == (0:Rat) && m == 0 && Bool.false == Bool.false then Bool.false else Bool.false)=x
      simp only [zero_add,ite_self]
      exact decoded
    · by_cases m0 : m=0
      · have xz : x=negativeZero := decode_negative_zero x (m0 ▸ h)
        rw [xz]
        decide +kernel
      · have nz : x≠negativeZero := by
          intro eq
          rw [eq,negative_zero_decode] at h
          exact m0 (by injection h with _ hm; exact hm.symm)
        simp only [bfAdd,FP.add,FP.CastExact.prepare_ieee,zero_decode,h,xn,if_false,nz]
        change FP.round .bf16 .ieeeValue (0 + -m)
          (if 0 == (0:Rat) && m == 0 && Bool.false == Bool.true then Bool.false else Bool.false)=x
        simp only [zero_add,ite_self]
        exact (add_zero_ignores_sign (-m) (neg_ne_zero.mpr m0) _ _).trans decoded

theorem add_negative_zero (x : Value .bf16) :
    bfAdd negativeZero x = FP.cast .bf16 .ieeeValue x := by
  cases hd : x.decode with
  | infinity s => simp [bfAdd,FP.add,FP.cast,negative_zero_decode,hd]
  | nan s quiet payload => simp [bfAdd,FP.add,FP.cast,negative_zero_decode,hd]
  | finite s m =>
    simp only [bfAdd,FP.add,FP.cast,FP.CastExact.prepare_ieee,negative_zero_decode,hd]
    cases s
    · change FP.round .bf16 .ieeeValue (-0+m)
          (if (0:Rat)==0 && m==0 && Bool.true==Bool.false then Bool.true else Bool.false) =
        FP.round .bf16 .ieeeValue m Bool.false
      simp
    · change FP.round .bf16 .ieeeValue (-0 + -m)
          (if (0:Rat)==0 && m==0 && Bool.true==Bool.true then Bool.true else Bool.false) =
        FP.round .bf16 .ieeeValue (-m) Bool.true
      rw [neg_zero,zero_add]
      by_cases isZero : m=0
      · simp [isZero]
      · exact add_zero_ignores_sign (-m) (neg_ne_zero.mpr isZero) _ _

private def signedRat (negative : Bool) (v : Rat) : Rat := if negative then -v else v

theorem add_quantum (x y : Value .bf16) (sx sy : Bool) (a b : Rat)
    (hx : x.decode=.finite sx a) (hy : y.decode=.finite sy b)
    (nonzero : signedRat sx a + signedRat sy b ≠0) :
    quantum ≤ (signedRat sx a + signedRat sy b).abs := by
  obtain ⟨u,hu⟩ := decode_lattice x sx a hx
  obtain ⟨v,hv⟩ := decode_lattice y sy b hy
  let k : Int := (if sx then -(u:Int) else (u:Int)) + (if sy then -(v:Int) else (v:Int))
  have value : signedRat sx a + signedRat sy b = (k:Rat)*quantum := by
    rw [hu,hv]
    cases sx <;> cases sy <;> simp [k,signedRat] <;> ring
  have kNonzero : k≠0 := by
    intro z
    apply nonzero
    rw [value,z]
    simp
  rw [value]
  by_cases low : k<0
  · have h : (k:Rat)≤-1 := by exact_mod_cast (show k≤-1 by omega)
    have nonpos : ((k:Rat)*quantum)≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) quantum_pos.le
    rw [Rat.abs_of_nonpos nonpos]
    nlinarith [mul_le_mul_of_nonneg_right h quantum_pos.le]
  · have h : (1:Rat)≤(k:Rat) := by exact_mod_cast (show 1≤k by omega)
    have nonneg : 0≤((k:Rat)*quantum) := mul_nonneg (by linarith) quantum_pos.le
    rw [Rat.abs_of_nonneg nonneg]
    nlinarith [mul_le_mul_of_nonneg_right h quantum_pos.le]

private theorem normalization_of_finite_sum (x y : Value .bf16) (sx sy : Bool) (u v : Rat)
    (hx : x.decode=.finite sx u) (hy : y.decode=.finite sy v)
    (xNotNegZero : x≠negativeZero) :
    bfAdd zero (bfAdd x y) = bfAdd x y := by
  let q := signedRat sx u + signedRat sy v
  have flag :
      (if u==0 && v==0 && sx==sy then sx else Bool.false)=Bool.false := by
    cases sx <;> cases sy <;> simp
    intro uz _
    exact (xNotNegZero (decode_negative_zero x (uz ▸ hx))).elim
  have arithmetic : bfAdd x y = FP.round .bf16 .ieeeValue q Bool.false := by
    unfold bfAdd FP.add
    simp only [FP.CastExact.prepare_ieee,hx,hy]
    change FP.round .bf16 .ieeeValue q (if u==0 && v==0 && sx==sy then sx else Bool.false)=_
    rw [flag]
  rw [arithmetic,add_positive_zero]
  by_cases q0 : q=0
  · rw [q0]
    decide +kernel
  · have separated := add_quantum x y sx sy u v hx hy q0
    have noNegativeZero := round_at_quantum_neq_zero q separated Bool.false Bool.true
    rw [FP.BitValueRoundClassification.round_not_nan]
    simp only [Bool.false_eq_true,if_false,if_neg noNegativeZero]

private theorem zero_qnan : bfAdd zero (Value.qNaN .bf16)=Value.qNaN .bf16 := by decide +kernel
private theorem zero_infinity (s : Bool) : bfAdd zero (Value.infinity .bf16 s)=Value.infinity .bf16 s := by
  cases s <;> decide +kernel

private theorem normalization_of_sum (x y : Value .bf16) (xNotNegZero : x≠negativeZero) :
    bfAdd zero (bfAdd x y) = bfAdd x y := by
  cases hx : x.decode with
  | nan sign quiet payload =>
    have eq : bfAdd x y = Value.qNaN .bf16 := by simp [bfAdd,FP.add,hx]
    rw [eq]
    exact zero_qnan
  | infinity sign =>
    cases hy : y.decode with
    | nan s quiet payload =>
      have eq : bfAdd x y = Value.qNaN .bf16 := by simp [bfAdd,FP.add,hx,hy]
      rw [eq]
      exact zero_qnan
    | infinity sy =>
      by_cases agree : sign = sy
      · have eq : bfAdd x y=Value.infinity .bf16 sign := by simp [bfAdd,FP.add,hx,hy,agree]
        rw [eq]
        exact zero_infinity sign
      · have eq : bfAdd x y=Value.qNaN .bf16 := by simp [bfAdd,FP.add,hx,hy,agree]
        rw [eq]
        exact zero_qnan
    | finite sy mag =>
      have eq : bfAdd x y=Value.infinity .bf16 sign := by simp [bfAdd,FP.add,hx,hy]
      rw [eq]
      exact zero_infinity sign
  | finite sx mag =>
    cases hy : y.decode with
    | finite sy m => exact normalization_of_finite_sum x y sx sy mag m hx hy xNotNegZero
    | infinity sy =>
      have eq : bfAdd x y=Value.infinity .bf16 sy := by simp [bfAdd,FP.add,hx,hy]
      rw [eq]
      exact zero_infinity sy
    | nan sign quiet payload =>
      have eq : bfAdd x y=Value.qNaN .bf16 := by simp [bfAdd,FP.add,hx,hy]
      rw [eq]
      exact zero_qnan

theorem zero_padding_switch (x y : Value .bf16) :
    bfAdd (bfAdd zero x) y = bfAdd zero (bfAdd x y) := by
  by_cases nx : x=negativeZero
  · subst x
    have first : bfAdd zero negativeZero = zero := by decide +kernel
    rw [first,add_negative_zero,FP.CastExact.cast_same]
    split
    · rename_i isNan
      rw [add_positive_zero y,isNan]
      exact zero_qnan.symm
    · rfl
  · by_cases nan : x.isNaN=Bool.true
    · have decodeNan : ∃ s signalling payload, x.decode=.nan s signalling payload := by
        cases hx : x.decode
        · rw [FP.CastExact.isNaN_of_decode_finite _ _ _ hx] at nan
          contradiction
        · rw [FP.CastExact.isNaN_of_decode_infinity _ _ hx] at nan
          contradiction
        · exact ⟨_,_,_,rfl⟩
      obtain ⟨s,t,p,decodeNaN⟩ := decodeNan
      have left : bfAdd (Value.qNaN .bf16) y = Value.qNaN .bf16 := by
        have qnan : (Value.qNaN .bf16).decode=.nan Bool.false Bool.false 64 := by decide +kernel
        simp [bfAdd,FP.add,qnan]
      have right : bfAdd x y = Value.qNaN .bf16 := by simp [bfAdd,FP.add,decodeNaN]
      rw [add_positive_zero x,nan]
      simp only [↓reduceIte,left,right,zero_qnan]
    · have unchanged : bfAdd zero x=x := by
        rw [add_positive_zero,if_neg nan,if_neg nx]
      rw [unchanged,normalization_of_sum x y nx]

#axiomsClean zero_padding_switch
#axiomsClean add_quantum
#axiomsClean add_positive_zero
#axiomsClean add_negative_zero
end
end VeriTile.Triton.FP.RopeLayout.Gradient
