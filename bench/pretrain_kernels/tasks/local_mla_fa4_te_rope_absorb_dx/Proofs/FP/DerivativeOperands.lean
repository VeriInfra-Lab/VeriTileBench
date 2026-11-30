import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateDeltas

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.DerivativeOperands
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScoreSource (body limits slice)
open CandidateScores (backend)
open CandidateProjections (keep)
open CandidateGradientCastPass (WideZeros Zeros)
open CandidateGradientFirstCasts (Stage stageRows inputRegion)
open CandidateDeltas (Delta Rebuilt LogNormalizers)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

structure ZerosAt (seq : Sequence) (s : State Word) : Prop where
  value : WideZeros s seq .value
  gradient : WideZeros s seq .upstream
  output : WideZeros s seq .output

private theorem zeroCast (rest : Algebra Word) (seq : Sequence) (stage : Stage) (s : State Word)
    (word : MemoryAs s (inputRegion stage) (2 * stageRows stage) (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice body (CandidateGradientCastPass.offset seq stage) 5) s t ∧ WideZeros t seq stage := by
  cases seq
  · exact CandidateGradientFirstWords.zeros rest s stage word
  · apply CandidateGradientSecondWords.zeros rest s stage
    cases stage <;> exact word

theorem casts (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (value : Zeros s (inputRegion .value)) (grad : Zeros s (inputRegion .upstream)) (output : Zeros s (inputRegion .output)) :
    ∃ t, Trace (backend rest) limits (slice body (CandidateGradientCastPass.offset seq .value) 15) s t ∧ ZerosAt seq t := by
  obtain ⟨a, first, v⟩ := zeroCast rest seq .value s value
  obtain ⟨b, second, g⟩ := zeroCast rest seq .upstream a (keep first (by cases seq <;> decide +kernel) grad)
  obtain ⟨t, third, o⟩ := zeroCast rest seq .output b (keep (first.concat second) (by cases seq <;> decide +kernel) output)
  exact ⟨t, pin (first.concat (second.concat third)) (by cases seq <;> rfl),
    ⟨keep (second.concat third) (by cases seq <;> decide +kernel) v, keep third (by cases seq <;> decide +kernel) g, o⟩⟩

private def rowOffset : Sequence → Nat
  | .first => 487
  | .second => 610
private theorem rows (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (g : WideZeros s seq .upstream) (o : WideZeros s seq .output) :
    ∃ t, Trace (backend rest) limits (slice body (rowOffset seq) 11) s t ∧
      CandidateGradientDerivativeWords.Zeros t (CandidateGradientDerivative.rightInput seq .subtract) 1024 := by
  cases seq
  · exact CandidateAdjointRows.First.execute rest s g o
  · exact CandidateAdjointRows.Second.execute rest s g o

theorem deltas (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (scores : CandidateGradientNormalizeWords.MaskedScores s seq) (saved : LogNormalizers s) (z : ZerosAt seq s) :
    ∃ t, Trace (backend rest) limits (slice body (CandidateGradientNormalize.offset seq .subtract) 35) s t ∧
      Delta seq t ∧ Rebuilt seq t := by
  obtain ⟨b, normalized, probabilities⟩ := CandidateGradientNormalizeWords.execute rest s seq scores saved
  obtain ⟨c, rowWords, summed⟩ := rows rest seq b (keep normalized (by cases seq <;> decide +kernel) z.gradient)
    (keep normalized (by cases seq <;> decide +kernel) z.output)
  have beforeDot := normalized.concat rowWords
  obtain ⟨d, products, dotted⟩ := CandidateScoreAdjoint.execute rest seq c
    (keep beforeDot (by cases seq <;> decide +kernel) z.gradient)
    (keep beforeDot (by cases seq <;> decide +kernel) z.value)
  have productsReady : CandidateGradientDerivativeWords.Zeros d (CandidateGradientDerivative.input seq .subtract) 131072 := by
    cases seq <;> exact dotted
  obtain ⟨e, subtracted, diff⟩ := CandidateGradientDerivativeWords.subtract rest d seq
    productsReady (keep products (by cases seq <;> decide +kernel) summed)
  have probabilityE : Rebuilt seq e :=
    keep (rowWords.concat (products.concat subtracted)) (by cases seq <;> decide +kernel) probabilities
  have left : MemoryAs e (CandidateGradientDerivative.input seq .multiply) 131072 (fun i => fp (if !(causalOff i) then one32 else zero32)) := by
    have same i : (if !(causalOff i) then one32 else zero32) = CandidateGradientNormalizeWords.probability i := by
      cases active : causalOff i <;> simp [CandidateGradientNormalizeWords.probability, active]
    cases seq <;> simpa only [same] using probabilityE
  have right : CandidateGradientDerivativeWords.Zeros e (CandidateGradientDerivative.rightInput seq .multiply) 131072 := by
    cases seq <;> exact diff
  obtain ⟨t, multiplied, delta⟩ := CandidateGradientDerivativeWords.multiply rest e seq (fun i => !(causalOff i)) left right
  exact ⟨t, pin (normalized.concat (rowWords.concat (products.concat (subtracted.concat multiplied)))) (by cases seq <;> rfl),
    delta, keep multiplied (by cases seq <;> decide +kernel) probabilityE⟩
#axiomsClean casts
#axiomsClean deltas
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.DerivativeOperands
