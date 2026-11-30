import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateBackwardDelta
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientNarrow

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardProducts

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp causalOff)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateGradientCastPass (port Output)
open CandidateBackwardWeights (slice limits Weights weightPort carry frameFor weights_form)
open CandidateBackwardDelta (Delta)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 2500000

private def keyStage : Sequence → CandidateGradientAdjoints.Stage
  | .first => .firstKey
  | .second => .secondKey

private def valueStage : Sequence → CandidateGradientAdjoints.Stage
  | .first => .firstValue
  | .second => .secondValue

def beginAt (seq : Sequence) : Nat := CandidateGradientAdjoints.offset (keyStage seq)

abbrev KeyGradient (seq : Sequence) (s : State Word) :=
  MemoryAs s (CandidateGradientNarrow.output seq .key) 262144 (fun _ => bf plus16)

abbrev ValueGradient (seq : Sequence) (s : State Word) :=
  MemoryAs s (CandidateGradientNarrow.output seq .value) 262144 (fun _ => bf plus16)

private theorem key_products (seq : Sequence) (s : State Word) (delta : Delta seq s) (input : Output seq s) :
    CandidateGradientAdjoints.Products (keyStage seq) s := by
  cases seq
  · exact CandidateGradientAdjoints.key_products .firstKey s delta input.query
  · exact CandidateGradientAdjoints.key_products .secondKey s delta input.query

private theorem value_products (seq : Sequence) (s : State Word) (weights : Weights seq s)
    (gradient : CandidateGradientCastPass.WideZeros s seq .upstream) :
    CandidateGradientAdjoints.Products (valueStage seq) s := by
  have word := weights_form seq s weights
  cases seq
  · exact CandidateGradientAdjoints.value_products .firstValue s (fun i => !(causalOff i)) word gradient
  · exact CandidateGradientAdjoints.value_products .secondValue s (fun i => !(causalOff i)) word gradient

private theorem key_layout (seq : Sequence) :
    slice (beginAt seq) 4 ++ (slice (CandidateGradientNarrow.offset seq .scale) 5 ++
      slice (CandidateGradientNarrow.offset seq .key) 5) = slice (beginAt seq) 14 := by
  cases seq <;> rfl

private theorem final_layout (seq : Sequence) :
    slice (beginAt seq) 14 ++ (slice (CandidateGradientAdjoints.offset (valueStage seq)) 4 ++
      slice (CandidateGradientNarrow.offset seq .value) 5) = slice (beginAt seq) 23 := by
  cases seq <;> rfl

private theorem key_frame (seq : Sequence) :
    ([weightPort seq, port seq .upstream] : List RegionName).all
      (fun r => (slice (beginAt seq) 14).all (avoids r)) = Bool.true := by
  cases seq <;> decide +kernel

private theorem value_frame (seq : Sequence) :
    (slice (CandidateGradientAdjoints.offset (valueStage seq)) 4 ++
      slice (CandidateGradientNarrow.offset seq .value) 5).all
        (avoids (CandidateGradientNarrow.output seq .key)) = Bool.true := by
  cases seq <;> decide +kernel

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (delta : Delta seq s) (weights : Weights seq s) (input : Output seq s) :
    ∃ t, Trace (backend rest) limits (slice (beginAt seq) 23) s t ∧ KeyGradient seq t ∧ ValueGradient seq t := by
  obtain ⟨a, keyTrace, adjointKey⟩ := CandidateGradientAdjoints.execute rest (keyStage seq) s
    (key_products seq s delta input)
  have unscaled : MemoryAs a (CandidateGradientNarrow.input seq .scale) 262144 (fun _ => fp zero32) := by
    cases seq <;> exact adjointKey
  obtain ⟨b, scaleTrace, scaled⟩ := CandidateGradientNarrow.execute rest seq .scale a unscaled
  have keyInput : MemoryAs b (CandidateGradientNarrow.input seq .key) 262144 (fun _ => fp zero32) := by
    cases seq <;> exact scaled
  obtain ⟨c, narrowKey, key⟩ := CandidateGradientNarrow.execute rest seq .key b keyInput
  have keyRun := pin (keyTrace.concat (scaleTrace.concat narrowKey)) (key_layout seq)
  have weightsReady := carry keyRun (frameFor (key_frame seq) (by simp)) weights
  have gradientReady := carry keyRun (frameFor (key_frame seq) (by simp)) input.gradient
  obtain ⟨d, valueTrace, adjointValue⟩ := CandidateGradientAdjoints.execute rest (valueStage seq) c
    (value_products seq c weightsReady gradientReady)
  have valueInput : MemoryAs d (CandidateGradientNarrow.input seq .value) 262144 (fun _ => fp zero32) := by
    cases seq <;> exact adjointValue
  obtain ⟨t, narrowValue, value⟩ := CandidateGradientNarrow.execute rest seq .value d valueInput
  have valueRun := valueTrace.concat narrowValue
  exact ⟨t, pin (keyRun.concat valueRun) (final_layout seq),
    carry valueRun (value_frame seq) key, value⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateBackwardProducts
