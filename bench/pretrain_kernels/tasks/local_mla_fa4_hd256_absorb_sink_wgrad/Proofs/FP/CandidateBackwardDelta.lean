import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateBackwardWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientRows
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientScoreAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientDerivativeWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardDelta

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateGradientCastPass (Output)
open CandidateGradientDerivative (input rightInput output offset)
open CandidateGradientDerivativeWords (Zeros)
open CandidateBackwardWeights (slice limits Weights weightPort carry carryCasts castPorts weights_form)

noncomputable section
set_option maxRecDepth 20500
set_option maxHeartbeats 2100000

def rowStart : Sequence → Nat
  | .first => 517
  | .second => 626

def adjointStart (seq : Sequence) : Nat := rowStart seq + 11

abbrev Delta (seq : Sequence) (s : State Word) :=
  Zeros s (output seq .multiply) 131072

private theorem rows (rest : Algebra Word) (seq : Sequence) (s : State Word) (words : Output seq s) :
    ∃ t, Trace (backend rest) limits (slice (rowStart seq) 11) s t ∧ Zeros t (rightInput seq .subtract) 1024 := by
  cases seq
  · exact CandidateGradientRows.first rest s words.gradient words.output
  · exact CandidateGradientRows.second rest s words.gradient words.output

private theorem score_adjoint (rest : Algebra Word) (seq : Sequence) (s : State Word) (words : Output seq s) :
    ∃ t, Trace (backend rest) limits (slice (adjointStart seq) 4) s t ∧ Zeros t (input seq .subtract) 131072 := by
  cases seq
  · exact CandidateGradientScoreAdjoint.First.execute rest s words.gradient words.value
  · exact CandidateGradientScoreAdjoint.Second.execute rest s words.gradient words.value

private theorem row_frame (seq : Sequence) :
    (castPorts seq).all (fun r => (slice (rowStart seq) 11).all (avoids r)) = Bool.true := by
  cases seq <;> decide +kernel

private theorem keep_row_sum (seq : Sequence) :
    (slice (adjointStart seq) 4).all (avoids (rightInput seq .subtract)) = Bool.true := by
  cases seq <;> decide +kernel

private theorem mask_frame (seq : Sequence) (count : Nat) (which : count = 20 ∨ count = 25) :
    (slice (rowStart seq) count).all (avoids (weightPort seq)) = Bool.true := by
  rcases which with rfl | rfl <;> cases seq <;> decide +kernel

private theorem keep_casts (seq : Sequence) :
    (castPorts seq).all (fun r => (slice (rowStart seq) 25).all (avoids r)) = Bool.true := by
  cases seq <;> decide +kernel

private theorem through_subtract (seq : Sequence) :
    slice (rowStart seq) 11 ++ (slice (adjointStart seq) 4 ++ slice (offset seq .subtract) 5) =
      slice (rowStart seq) 20 := by cases seq <;> rfl

private theorem whole (seq : Sequence) :
    slice (rowStart seq) 20 ++ slice (offset seq .multiply) 5 = slice (rowStart seq) 25 := by
  cases seq <;> rfl

private theorem mul_inputs (seq : Sequence) (s : State Word) (weights : Weights seq s) :
    MemoryAs s (input seq .multiply) 131072 (fun i => fp (if !(causalOff i) then one32 else zero32)) := by
  have h := weights_form seq s weights
  cases seq <;> exact h

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (inputWords : Output seq s) (weights : Weights seq s) :
    ∃ t, Trace (backend rest) limits (slice (rowStart seq) 25) s t ∧
      Delta seq t ∧ Weights seq t ∧ Output seq t := by
  obtain ⟨a, rowTrace, summed⟩ := rows rest seq s inputWords
  obtain ⟨b, adjointTrace, adjointWords⟩ := score_adjoint rest seq a
    (carryCasts rowTrace (row_frame seq) inputWords)
  obtain ⟨c, subTrace, subWords⟩ := CandidateGradientDerivativeWords.subtract rest b seq adjointWords
    (carry adjointTrace (keep_row_sum seq) summed)
  have prep := pin (rowTrace.concat (adjointTrace.concat subTrace)) (through_subtract seq)
  have diff : Zeros c (rightInput seq .multiply) 131072 := by cases seq <;> exact subWords
  obtain ⟨t, mulTrace, delta⟩ := CandidateGradientDerivativeWords.multiply rest c seq (fun i => !(causalOff i))
    (mul_inputs seq c (carry prep (mask_frame seq 20 (Or.inl rfl)) weights)) diff
  have trace := pin (prep.concat mulTrace) (whole seq)
  exact ⟨t, trace, delta, carry trace (mask_frame seq 25 (Or.inr rfl)) weights,
    carryCasts trace (keep_casts seq) inputWords⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardDelta
