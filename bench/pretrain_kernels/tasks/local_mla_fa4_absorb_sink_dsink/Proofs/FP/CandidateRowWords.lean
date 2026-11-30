import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CausalProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSoftmax

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateRowWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity maximum32 unnormalized)
open VeriTile.Triton.FP.NonAbsorbWideScore (elementary witnessRest model exact_exps)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad
open CausalProbability (activeCount active_count_pos active_count_le countWord)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkSoftmax (rowValue row_value)

noncomputable section

private abbrev scoreValue := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
attribute [local irreducible] List.finRange

def logit (row : Fin 128) (lane : Fin 129) : FP.Value .fp32 :=
  if live : lane.val < 128 then CausalProbability.score row ⟨lane.val, live⟩ else negativeInfinity

def weight (row : Fin 128) (lane : Fin 129) : FP.Value .fp32 :=
  if lane.val ≤ row.val then one32 else zero32

def probability (row : Fin 128) (lane : Fin 129) : FP.Value .fp32 :=
  FP.div .ieeeValue (weight row lane) (countWord (activeCount row))

private theorem fold_last {α : Type} (n : Nat) (step : α → Fin (n + 1) → α) (init : α) :
    (List.finRange (n + 1)).foldl step init =
      step ((List.finRange n).foldl (fun a j => step a j.castSucc) init) (Fin.last n) := by
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  rfl

theorem front (row lane : Fin 128) : logit row lane.castSucc = CausalProbability.score row lane := by
  unfold logit
  exact dif_pos lane.isLt

theorem last (row : Fin 128) : logit row (Fin.last 128) = negativeInfinity :=
  dif_neg (by decide)

theorem peak (row : Fin 128) :
    (List.finRange 129).foldl (fun a j => maximum32 a (logit row j)) negativeInfinity = scoreValue := by
  rw [fold_last 128]
  simp only [front, CausalProbability.peak, last]
  decide +kernel

private theorem sink_weight (rest : Algebra Word) (p : Option ComputeDType) :
    unnormalized (elementary (witnessRest rest)) p negativeInfinity scoreValue = store32 zero32 := by
  change (model (witnessRest rest)).unary p .exp (store32 (FP.sub .ieeeValue negativeInfinity scoreValue)) = _
  rw [show FP.sub .ieeeValue negativeInfinity scoreValue = negativeInfinity by decide +kernel]
  exact (exact_exps rest p).2.1

theorem total (rest : Algebra Word) (p : Option ComputeDType) (row : Fin 128) :
    (List.finRange 129).foldl (fun a j => FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (logit row j) scoreValue).f32) zero32 =
        countWord (activeCount row) := by
  rw [fold_last 128]
  simp only [front, CausalProbability.denominator, last, sink_weight, store32]
  have holds : ∀ n : Fin 129, FP.add .ieeeValue (countWord n.val) zero32 = countWord n.val := by
    decide +kernel
  exact holds ⟨activeCount row, Nat.lt_succ_of_le (active_count_le row)⟩

theorem numerator (rest : Algebra Word) (p : Option ComputeDType) (row : Fin 128) (lane : Fin 129) :
    unnormalized (elementary (witnessRest rest)) p (logit row lane) scoreValue = store32 (weight row lane) := by
  by_cases live : lane.val < 128
  · let j : Fin 128 := ⟨lane.val, live⟩
    have index : j.castSucc = lane := Fin.ext rfl
    rw [← index, front, CausalProbability.numerator]
    rfl
  · have isSink : lane = Fin.last 128 := by
      apply Fin.ext
      change lane.val = 128
      have h := lane.isLt
      omega
    have inactive : ¬ lane.val ≤ row.val := by have h := row.isLt; omega
    rw [show logit row lane = negativeInfinity by rw [isSink, last], sink_weight, weight, if_neg inactive]

theorem normalized {rows : Nat} (rest : Algebra Word)
    (source : Values Word .real [rows, 129]) (i : Fin rows) (row : Fin 128) (lane : Fin 129)
    (reads : ∀ j : Fin 129, source (i, j, PUnit.unit) = store32 (logit row j)) :
    rowValue (elementary (witnessRest rest)) source i (store32 (logit row lane)) =
      store32 (probability row lane) := by
  rw [row_value (elementary (witnessRest rest)) source i (logit row) lane reads
    scoreValue (countWord (activeCount row)) (peak row) (total rest _ row), numerator]
  rfl

/-- The candidate multiplies its rounded BF16 probabilities by BF16 zero values. -/
theorem zero_value_product (row : Fin 128) (lane : Fin 129) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (probability row lane)))
      (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
  have checked : ∀ (n : Fin 129) (active : Bool), 0 < n.val →
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue
        (FP.div .ieeeValue (if active then one32 else zero32) (countWord n.val))))
        (FP.cast .fp32 .ieeeValue plus16) = zero32 := by
    decide +kernel
  simpa only [probability, weight, decide_eq_true_eq, Fin.val_mk] using
    checked ⟨activeCount row, Nat.lt_succ_of_le (active_count_le row)⟩
      (decide (lane.val ≤ row.val)) (active_count_pos row)

#axiomsClean peak
#axiomsClean total
#axiomsClean numerator
#axiomsClean normalized
#axiomsClean zero_value_product

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateRowWords
