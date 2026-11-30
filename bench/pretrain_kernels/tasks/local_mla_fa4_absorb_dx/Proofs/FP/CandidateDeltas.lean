import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalizeWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateAdjointRows
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScoreAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientDerivativeWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDeltas

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs causalOff fp)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateScoreSource (body limits slice)
open CandidateScores (backend)
open CandidateProjections (keep)
open CandidateGradientCastPass (Output)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000

abbrev LogNormalizers := CandidateGradientNormalizeWords.LogNormalizers
abbrev Rebuilt (seq : Sequence) (s : State Word) :=
  MemoryAs s (CandidateGradientNormalize.output seq .exp) 131072
    (fun i => fp (CandidateGradientNormalizeWords.probability i))
abbrev Delta (seq : Sequence) (s : State Word) :=
  MemoryAs s (CandidateGradientDerivative.output seq .multiply) 131072 (fun _ => fp zero32)

private def rowOffset : Sequence → Nat
  | .first => 487
  | .second => 610

private theorem rows (rest : Algebra Word) (seq : Sequence) (s : State Word) (casts : Output seq s) :
    ∃ t, Trace (backend rest) limits (slice body (rowOffset seq) 11) s t ∧
      CandidateGradientDerivativeWords.Zeros t (CandidateGradientDerivative.rightInput seq .subtract) 1024 := by
  cases seq
  · exact CandidateAdjointRows.First.execute rest s casts.gradient casts.output
  · exact CandidateAdjointRows.Second.execute rest s casts.gradient casts.output

private def castPorts (seq : Sequence) : List RegionName :=
  [CandidateGradientCastPass.port seq .query, CandidateGradientCastPass.port seq .key,
   CandidateGradientCastPass.port seq .value, CandidateGradientCastPass.port seq .upstream,
   CandidateGradientCastPass.port seq .output]

private theorem carryCasts {M : Algebra Word} {code : List ComputeStmt} {s t : State Word} {seq : Sequence}
    (ran : Trace M limits code s t)
    (frame : (castPorts seq).all (fun p => code.all (avoids p)) = Bool.true)
    (known : Output seq s) : Output seq t :=
  ⟨keep ran (List.all_eq_true.mp frame _ (by simp [castPorts])) known.query,
    keep ran (List.all_eq_true.mp frame _ (by simp [castPorts])) known.key,
    keep ran (List.all_eq_true.mp frame _ (by simp [castPorts])) known.value,
    keep ran (List.all_eq_true.mp frame _ (by simp [castPorts])) known.gradient,
    keep ran (List.all_eq_true.mp frame _ (by simp [castPorts])) known.output⟩

private theorem normalizersRetained (seq : Sequence) :
    (slice body (CandidateGradientScores.offset seq) 26).all (avoids "candidate_vcat_6") = Bool.true := by
  cases seq <;> decide +kernel

private theorem beforeDot (seq : Sequence) :
    slice body (CandidateGradientScores.offset seq) 26 ++
      (slice body (CandidateGradientNormalize.offset seq .subtract) 10 ++ slice body (rowOffset seq) 11) =
    slice body (CandidateGradientScores.offset seq) 47 := by cases seq <;> rfl

private theorem afterWeights (seq : Sequence) :
    slice body (rowOffset seq) 11 ++ (slice body (CandidateScoreAdjoint.offset seq) 4 ++
      slice body (CandidateGradientDerivative.offset seq .subtract) 5) = slice body (rowOffset seq) 20 := by
  cases seq <;> rfl

private theorem allStages (seq : Sequence) :
    slice body (CandidateGradientScores.offset seq) 26 ++
     (slice body (CandidateGradientNormalize.offset seq .subtract) 10 ++
      (slice body (rowOffset seq) 11 ++ (slice body (CandidateScoreAdjoint.offset seq) 4 ++
        (slice body (CandidateGradientDerivative.offset seq .subtract) 5 ++
          slice body (CandidateGradientDerivative.offset seq .multiply) 5)))) =
    slice body (CandidateGradientScores.offset seq) 61 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : Output seq s) (saved : LogNormalizers s) :
    ∃ t, Trace (backend rest) limits (slice body (CandidateGradientScores.offset seq) 61) s t ∧
      Delta seq t ∧ Rebuilt seq t ∧ Output seq t := by
  obtain ⟨a, scores, word⟩ := CandidateGradientScores.execute rest seq s casts
  have logits : CandidateGradientNormalizeWords.MaskedScores a seq := by cases seq <;> exact word
  obtain ⟨b, normalized, probabilities⟩ := CandidateGradientNormalizeWords.execute rest a seq
    logits (keep scores (normalizersRetained seq) saved)
  have castsB := carryCasts (scores.concat normalized) (by cases seq <;> decide +kernel) casts
  obtain ⟨c, rowWords, summed⟩ := rows rest seq b castsB
  have throughRows := pin (scores.concat (normalized.concat rowWords)) (beforeDot seq)
  have castsC := carryCasts throughRows (by cases seq <;> decide +kernel) casts
  obtain ⟨d, products, dotted⟩ := CandidateScoreAdjoint.execute rest seq c castsC.gradient castsC.value
  have productsReady : CandidateGradientDerivativeWords.Zeros d (CandidateGradientDerivative.input seq .subtract) 131072 := by
    cases seq <;> exact dotted
  obtain ⟨e, subtracted, diff⟩ := CandidateGradientDerivativeWords.subtract rest d seq
    productsReady (keep products (by cases seq <;> decide +kernel) summed)
  have probabilityE : Rebuilt seq e :=
    keep (pin (rowWords.concat (products.concat subtracted)) (afterWeights seq))
      (by cases seq <;> decide +kernel) probabilities
  have left : MemoryAs e (CandidateGradientDerivative.input seq .multiply) 131072
      (fun i => fp (if !(causalOff i) then one32 else zero32)) := by
    have same i : (if !(causalOff i) then one32 else zero32) =
        CandidateGradientNormalizeWords.probability i := by
      cases active : causalOff i <;> simp [CandidateGradientNormalizeWords.probability, active]
    cases seq <;> simpa only [same] using probabilityE
  have right : CandidateGradientDerivativeWords.Zeros e (CandidateGradientDerivative.rightInput seq .multiply) 131072 := by
    cases seq <;> exact diff
  obtain ⟨t, multiplied, delta⟩ := CandidateGradientDerivativeWords.multiply rest e seq
    (fun i => !(causalOff i)) left right
  have walk := pin (scores.concat (normalized.concat (rowWords.concat (products.concat
      (subtracted.concat multiplied))))) (allStages seq)
  exact ⟨t, walk, delta, keep multiplied (by cases seq <;> decide +kernel) probabilityE,
    carryCasts walk (by cases seq <;> decide +kernel) casts⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateDeltas
