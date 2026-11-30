import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateRowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ScoreArithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateRowWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity maximum32 unnormalized foldl_fixed)
open VeriTile.Triton.FP.NonAbsorbWideScore (elementary model witnessRest exact_exps)
open VeriTile.Triton.FP.HD256NonAbsorbScore (scaledHDScore)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability
  (countWord activeCount)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkSoftmax
  (rowValue row_value)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
attribute [local irreducible] List.finRange

def logit (row : Fin 128) (lane : Fin 129) : FP.Value .fp32 :=
  if lane.val ≤ row.val then scaledHDScore else negativeInfinity

private theorem peak (row : Fin 128) :
    (List.finRange 129).foldl (fun a lane => maximum32 a (logit row lane)) negativeInfinity =
      scaledHDScore := by
  have first : maximum32 negativeInfinity (logit row 0) = scaledHDScore := by
    change maximum32 negativeInfinity (if (0 : Nat) ≤ row.val then scaledHDScore else negativeInfinity) = _
    rw [if_pos (Nat.zero_le _)]
    decide +kernel
  rw [List.finRange_succ, List.foldl_cons, first]
  exact foldl_fixed _ _ _ (fun lane _ => by unfold logit; split <;> decide +kernel)

private theorem numerator (rest : Algebra Word) (p : Option ComputeDType) (row : Fin 128) (lane : Fin 129) :
    unnormalized (elementary (witnessRest rest)) p (logit row lane) scaledHDScore =
      store32 (local_mla_fa4_absorb_sink_dsink.CandidateRowWords.weight row lane) := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue (logit row lane) scaledHDScore)) = _
  unfold logit local_mla_fa4_absorb_sink_dsink.CandidateRowWords.weight
  by_cases active : lane.val ≤ row.val
  · rw [if_pos active, if_pos active,
      show FP.sub .ieeeValue scaledHDScore scaledHDScore = zero32 by decide +kernel]
    exact (exact_exps rest p).1
  · rw [if_neg active, if_neg active,
      show FP.sub .ieeeValue negativeInfinity scaledHDScore = negativeInfinity by decide +kernel]
    exact (exact_exps rest p).2.1

private theorem total (rest : Algebra Word) (p : Option ComputeDType) (row : Fin 128) :
    (List.finRange 129).foldl (fun a lane => FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (logit row lane) scaledHDScore).f32) zero32 =
        countWord (activeCount row) := by
  have shared := local_mla_fa4_absorb_sink_dsink.CandidateRowWords.total rest p row
  simpa only [numerator, local_mla_fa4_absorb_sink_dsink.CandidateRowWords.numerator, store32] using shared

theorem normalized {rows : Nat} (rest : Algebra Word)
    (source : Values Word .real [rows, 129]) (i : Fin rows) (row : Fin 128) (lane : Fin 129)
    (reads : ∀ j : Fin 129, source (i, j, PUnit.unit) = store32 (logit row j)) :
    rowValue (elementary (witnessRest rest)) source i (store32 (logit row lane)) =
      store32 (local_mla_fa4_absorb_sink_dsink.CandidateRowWords.probability row lane) := by
  rw [row_value (elementary (witnessRest rest)) source i (logit row) lane reads
    scaledHDScore (countWord (activeCount row)) (peak row) (total rest _ row), numerator]
  rfl

#axiomsClean normalized
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateRowWords
