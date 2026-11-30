import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateBackwardProducts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardPass

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackwardWeights (slice limits carry frameFor)
open CandidateBackwardProducts (KeyGradient ValueGradient)
open CandidateGradientNormalizeWords (LogNormalizers)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000

def startAt (seq : Sequence) : Nat := CandidateGradientCastPass.offset seq .query

structure Input (s : State Word) : Prop where
  cast : CandidateGradientCastPass.Input s
  saved : LogNormalizers s

private theorem partition (seq : Sequence) :
    slice (startAt seq) 25 ++ (slice (CandidateBackwardWeights.scoreStart seq) 36 ++
      (slice (CandidateBackwardDelta.rowStart seq) 25 ++ slice (CandidateBackwardProducts.beginAt seq) 23)) =
        slice (startAt seq) 109 := by cases seq <;> rfl

private theorem keep_normalizers (seq : Sequence) :
    (slice (startAt seq) 25).all (avoids "candidate_vcat_10") = Bool.true := by
  cases seq <;> decide +kernel

private def inputs : List RegionName :=
  let r := CandidateGradientFirstCasts.inputRegion
  [r .query, r .key, r .value, r .upstream, r .output, "candidate_vcat_10"]

theorem preserve_inputs {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (ran : Trace M limits code s t)
    (frames : inputs.all (fun r => code.all (avoids r)) = Bool.true) (before : Input s) : Input t :=
  ⟨⟨carry ran (frameFor frames (by simp [inputs])) before.cast.query,
      carry ran (frameFor frames (by simp [inputs])) before.cast.key,
      carry ran (frameFor frames (by simp [inputs])) before.cast.value,
      carry ran (frameFor frames (by simp [inputs])) before.cast.gradient,
      carry ran (frameFor frames (by simp [inputs])) before.cast.output⟩,
    carry ran (frameFor frames (by simp [inputs])) before.saved⟩

private theorem cast_input_frame (seq : Sequence) :
    inputs.all (fun r => (slice (startAt seq) 109).all (avoids r)) = Bool.true := by
  cases seq <;> decide +kernel

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : Input s) :
    ∃ t, Trace (backend rest) limits (slice (startAt seq) 109) s t ∧
      KeyGradient seq t ∧ ValueGradient seq t ∧ Input t := by
  obtain ⟨a, castTrace, casts⟩ := CandidateGradientCastPass.execute rest seq s input.cast
  obtain ⟨b, weightTrace, weights, second⟩ := CandidateBackwardWeights.execute rest seq a casts
    (carry castTrace (keep_normalizers seq) input.saved)
  obtain ⟨c, deltaTrace, delta, probabilities, finalCasts⟩ := CandidateBackwardDelta.execute rest seq b second weights
  obtain ⟨t, productTrace, key, value⟩ := CandidateBackwardProducts.execute rest seq c delta probabilities finalCasts
  have ran := pin (castTrace.concat (weightTrace.concat (deltaTrace.concat productTrace))) (partition seq)
  exact ⟨t, ran, key, value, preserve_inputs ran (cast_input_frame seq) input⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardPass
