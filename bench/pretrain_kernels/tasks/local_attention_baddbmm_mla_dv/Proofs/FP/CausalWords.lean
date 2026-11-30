import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.FirstRow
import VeriTile.Triton.Float.CountConversionExact

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000

namespace Causal
abbrev maxFP32 := FP.MaximumExact.maximumValue
abbrev countWord := FP.CountConversion.Exact.fromNat

def masked (query key : Fin 128) : Bool := decide (query.val<key.val)

def favorsMask (candidate : Bool) (query : Fin 128) : Bool :=
  candidate && decide (query.val<127)

def keeps (candidate : Bool) (query key : Fin 128) : Bool :=
  masked query key == favorsMask candidate query

def score (mla candidate : Bool) (query key : Fin 128) : FP.Value .fp32 :=
  if masked query key then VeriTile.Triton.FP.FiniteMaskAttention.fillValue candidate
  else scoreWord mla candidate

def maximum (mla candidate : Bool) (query : Fin 128) : FP.Value .fp32 :=
  if favorsMask candidate query then candidateMask else scoreWord mla candidate

def exponent (candidate : Bool) (query key : Fin 128) : FP.Value .fp32 :=
  if keeps candidate query key then one32 else zero32

def count (candidate : Bool) (query : Fin 128) : Nat :=
  ((List.finRange 128).filter (keeps candidate query)).length

def prob (candidate : Bool) (query key : Fin 128) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (exponent candidate query key)
    (countWord (count candidate query)))

theorem unmask_first (query : Fin 128) : masked query 0=Bool.false := by
  simp [masked]

theorem list_peak_from_lower {α word : Type} (xs : List α) (isHigher : α→Bool)
    (step : word→α→word) (low high : word)
    (fromLow : ∀ x,step low x=if isHigher x then high else low)
    (fromHigh : ∀ x,step high x=high) :
    xs.foldl step low = if xs.any isHigher then high else low := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.foldl_cons,fromLow,List.any_cons]
    cases h : isHigher hd
    · simpa only [h,Bool.false_eq_true,if_false,Bool.false_or] using ih
    · simp only [Bool.true_or,if_true]
      exact fold_fixed step high tl (fun x _=>fromHigh x)

theorem score_seed (mla candidate : Bool) : maxFP32 inf32 (scoreWord mla candidate)
    = scoreWord mla candidate := by
  cases mla <;> cases candidate <;> decide +kernel

theorem old_dominates (mla mask : Bool) :
    maxFP32 (scoreWord mla Bool.false) (if mask then originalMask else scoreWord mla Bool.false)
      = scoreWord mla Bool.false := by
  cases mla <;> cases mask <;> decide +kernel

theorem new_keeps (mla mask : Bool) :
    maxFP32 (scoreWord mla Bool.true) (if mask then candidateMask else scoreWord mla Bool.true) =
      if mask then candidateMask else scoreWord mla Bool.true := by
  cases mla <;> cases mask <;> decide +kernel

theorem new_dominates (mla mask : Bool) :
    maxFP32 candidateMask (if mask then candidateMask else scoreWord mla Bool.true)=candidateMask := by
  cases mla <;> cases mask <;> decide +kernel

theorem max_word (mla candidate : Bool) (q : Fin 128) :
    (List.finRange 128).foldl (fun acc key=>maxFP32 acc (score mla candidate q key)) inf32 =
      maximum mla candidate q := by
  rw [List.finRange_succ,List.foldl_cons]
  simp only [score,unmask_first,Bool.false_eq_true,if_false,score_seed]
  let xs := (List.finRange 127).map Fin.succ
  cases candidate
  · change xs.foldl (fun acc key=>maxFP32 acc
      (if masked q key then originalMask else scoreWord mla Bool.false)) (scoreWord mla Bool.false) =
      scoreWord mla Bool.false
    exact fold_fixed _ _ _ (fun key _=>old_dominates mla (masked q key))
  · change xs.foldl (fun acc key=>maxFP32 acc
      (if masked q key then candidateMask else scoreWord mla Bool.true)) (scoreWord mla Bool.true) =
      if decide (q.val<127) then candidateMask else scoreWord mla Bool.true
    rw [list_peak_from_lower xs (masked q) _ (scoreWord mla Bool.true) candidateMask
      (fun key=>new_keeps mla (masked q key)) (fun key=>new_dominates mla (masked q key))]
    by_cases has : q.val<127
    · have last : (127 : Fin 128) ∈ xs := by
        exact List.mem_map.mpr ⟨(126 : Fin 127),List.mem_finRange _,by decide⟩
      have yes : xs.any (masked q) = Bool.true :=
        List.any_eq_true.mpr ⟨(127 : Fin 128),last,by simpa [masked] using has⟩
      simp [yes,has]
    · have last : q.val=127 := by have := q.isLt; omega
      have no : xs.any (masked q) = Bool.false := by
        apply List.any_eq_false.mpr
        intro k _
        have bound:=k.isLt
        simp [masked,last,show ¬127<k.val by omega]
      simp [no,has]

theorem exponent_word (mla candidate : Bool) (rest : Algebra Carrier) (q k : Fin 128) :
    (profile mla rest).unary (some .fp32) .exp
      ((profile mla rest).binary (some .fp32) .real .sub
        (value32 (score mla candidate q k)) (value32 (maximum mla candidate q))) =
        value32 (exponent candidate q k) := by
  have oldSelf : FP.sub .ieeeValue (scoreWord mla Bool.false) (scoreWord mla Bool.false)=zero32 := by
    cases mla <;> decide +kernel
  have newSelf : FP.sub .ieeeValue (scoreWord mla Bool.true) (scoreWord mla Bool.true)=zero32 := by
    cases mla <;> decide +kernel
  have oldMasked : FP.sub .ieeeValue originalMask (scoreWord mla Bool.false)=originalMask := by
    cases mla <;> decide +kernel
  have newMasked : FP.sub .ieeeValue candidateMask candidateMask=zero32 := by decide +kernel
  have exclude : ¬ q.val<127 → ¬ q.val<k.val := by
    have h:=k.isLt
    omega
  cases candidate
  · by_cases h : q.val<k.val
    · simpa [score,maximum,favorsMask,masked,keeps,exponent,h,subtract_word,oldMasked,
        VeriTile.Triton.FP.FiniteMaskAttention.fillValue] using exp_mask_profile mla rest
    · simpa [score,maximum,favorsMask,masked,keeps,exponent,h,subtract_word,oldSelf]
        using exp_zero_profile mla rest
  · by_cases last : q.val<127
    · by_cases h : q.val<k.val
      · simpa [score,maximum,favorsMask,masked,keeps,exponent,h,last,subtract_word,newMasked,
          VeriTile.Triton.FP.FiniteMaskAttention.fillValue] using exp_zero_profile mla rest
      · simpa [score,maximum,favorsMask,masked,keeps,exponent,h,last,subtract_word,shifted]
          using exp_shift_profile mla rest
    · have h := exclude last
      simpa [score,maximum,favorsMask,masked,keeps,exponent,h,last,subtract_word,newSelf]
        using exp_zero_profile mla rest

theorem positive_count (candidate : Bool) (q : Fin 128) :
    0 < count candidate q := by
  unfold count
  apply List.length_pos_iff.mpr
  by_cases h : favorsMask candidate q=Bool.true
  · have bound : q.val<127 := by
      simp [favorsMask] at h
      exact h.2
    have member : (127 : Fin 128) ∈ (List.finRange 128).filter (keeps candidate q) :=
      List.mem_filter.mpr ⟨List.mem_finRange _,by simp [keeps,masked,h,bound]⟩
    exact List.ne_nil_of_mem member
  · have f : favorsMask candidate q=Bool.false := Bool.eq_false_iff.mpr h
    have member : (0 : Fin 128) ∈ (List.finRange 128).filter (keeps candidate q) :=
      List.mem_filter.mpr ⟨List.mem_finRange _,by simp [keeps,unmask_first,f]⟩
    exact List.ne_nil_of_mem member

theorem count_bound (candidate : Bool) (q : Fin 128) : count candidate q≤128 := by
  unfold count
  simpa only [List.length_finRange] using
    (List.length_filter_le (p:=keeps candidate q) (l:=List.finRange 128))

theorem add_count_zero (i : Nat) (small : i≤FP.CountConversion.Exact.limit) :
    FP.add .ieeeValue (countWord i) zero32=countWord i := by
  have zero : zero32.decode=.finite Bool.false 0 := by decide +kernel
  rw [FP.CountConversion.Exact.add_of_nonnegative_decodes _ _ _ _
    (FP.CountConversion.Exact.fromNat_decode i small) zero]
  simp [countWord,FP.CountConversion.Exact.fromNat]

theorem fold_count {α : Type} (xs : List α) (p : α→Bool) (start : Nat)
    (small : start+xs.length ≤ FP.CountConversion.Exact.limit) :
    xs.foldl (fun acc key=>FP.add .ieeeValue acc (if p key then one32 else zero32)) (countWord start)=
      countWord (start+(xs.filter p).length) := by
  induction xs generalizing start with
  | nil => simp
  | cons key tail ih =>
    rw [List.foldl_cons]
    by_cases active : p key=Bool.true
    · have one : one32=countWord 1 := by decide +kernel
      simp only [active,if_true,List.filter_cons_of_pos,List.length_cons]
      have inc : FP.add .ieeeValue (countWord start) one32=countWord (start+1) := by
        rw [one]
        exact (FP.CountConversion.Exact.count_successor start (by simp at small; omega)).symm
      rw [inc]
      have e : start+1+(tail.filter p).length=start+((tail.filter p).length+1) := by omega
      rw [ih (start+1) (by simp at small; omega),e]
    · have f : p key=Bool.false := Bool.eq_false_iff.mpr active
      simp only [f,Bool.false_eq_true,if_false,List.filter_cons_of_neg,not_false_eq_true]
      rw [add_count_zero start (by simp at small; omega),ih start (by simp at small; omega)]

theorem denominator_word (candidate : Bool) (q : Fin 128) :
    (List.finRange 128).foldl (fun acc key=>FP.add .ieeeValue acc (exponent candidate q key)) zero32=
      countWord (count candidate q) := by
  simpa only [Nat.zero_add,exponent,count,show countWord 0=zero32 by rfl] using
    fold_count (List.finRange 128) (keeps candidate q) 0 (by decide +kernel)

#axiomsClean max_word
#axiomsClean exponent_word
#axiomsClean denominator_word
end Causal
end
end VeriTile.Triton.FP.BaddbmmMask
