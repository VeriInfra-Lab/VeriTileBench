import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.RowFold
import VeriTile.Triton.Float.CountConversionExact
import Mathlib.Analysis.Complex.ExponentialBounds

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed)
open VeriTile.Triton.FP.CountConversion.Exact (fromNat limit)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 15000000

def vocabSize : FP.Value .fp32 := FP.Value.ofBits .fp32 0x44800000

def logVocab : FP.Value .fp32 := FP.Value.ofBits .fp32 0x40ddce9e

/-- The exact logarithm lies strictly inside the two FP32 rounding midpoints. -/
theorem logVocab_interval :
    (29072699/4194304 : ℝ) < Real.log 1024 ∧ Real.log 1024 < (29072701/4194304 : ℝ) := by
  rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
  constructor <;> push_cast
  · linarith only [Real.log_two_gt_d9]
  · linarith only [Real.log_two_lt_d9]

theorem logVocab_word : logVocab.toRat? = some (7268175/1048576) := by decide +kernel

def repeatedSum (word : FP.Value .fp32) (count : Nat) (seed : FP.Value .fp32) : FP.Value .fp32 :=
  (List.replicate count word).foldl (FP.add .ieeeValue) seed

theorem repeatedSum_append (word : FP.Value .fp32) (m n : Nat) (seed : FP.Value .fp32) :
    repeatedSum word (m+n) seed = repeatedSum word n (repeatedSum word m seed) := by
  simp only [repeatedSum,List.replicate_add,List.foldl_append]

theorem fold_constant {α : Type} (indices : List α) (word seed : FP.Value .fp32) :
    indices.foldl (fun a _=> FP.add .ieeeValue a word) seed = repeatedSum word indices.length seed := by
  induction indices generalizing seed with
  | nil => rfl
  | cons i tail ih =>
    rw [List.foldl_cons,ih]
    rfl

theorem count_exact (base count : Nat) (bounded : base+count ≤ limit) :
    repeatedSum one32 count (fromNat base) = fromNat (base+count) := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    have total : base+1+count=base+(count+1) := by omega
    have first : FP.add .ieeeValue (fromNat base) one32=fromNat (base+1) := by
      have one : fromNat 1=one32 := FP.CountConversion.Exact.fromNat_one
      rw [←one,←FP.CountConversion.Exact.count_successor base (by omega)]
    simp only [repeatedSum,List.replicate_succ,List.foldl_cons]
    rw [first,←total]
    exact ih (base+1) (by omega)

theorem vocab_denominator :
    (List.finRange 1024).foldl (fun a _=>FP.add .ieeeValue a one32) zero32=vocabSize := by
  have zero : fromNat 0=zero32 := FP.CountConversion.Exact.count_zero
  rw [fold_constant,List.length_finRange,←zero,count_exact 0 1024 (by decide)]
  decide +kernel

#axiomsClean logVocab_interval
#axiomsClean logVocab_word
#axiomsClean repeatedSum_append
#axiomsClean fold_constant
#axiomsClean count_exact
#axiomsClean vocab_denominator
end
end VeriTile.Triton.FP.ChunkedLM
