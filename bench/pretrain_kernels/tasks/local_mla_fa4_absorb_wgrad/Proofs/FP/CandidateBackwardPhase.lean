import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateFirstBackwardSource.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateFirstBackwardSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateFirstBackwardSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateFirstBackwardSource.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateSecondBackwardSource.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateSecondBackwardSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateSecondBackwardSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateSecondBackwardSource.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateBackward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateBackwardPhase

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_dx.CandidateProjections (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstBackwardSource (former limits donorBody targetBody slice)

noncomputable section
set_option maxRecDepth 28500
set_option maxHeartbeats 18000000

private def donorOffset : Sequence → Nat
  | .first => 426
  | .second => 549

def offset : Sequence → Nat
  | .first => 426
  | .second => 535

private def names : Sequence → Renaming
  | .first => CandidateFirstBackwardSource.names
  | .second => CandidateSecondBackwardSource.names

def keyPort : Sequence → RegionName
  | .first => "candidate_vto_copy_43"
  | .second => "candidate_vto_copy_51"

def valuePort : Sequence → RegionName
  | .first => "candidate_vto_copy_44"
  | .second => "candidate_vto_copy_52"

structure Ready (seq : Sequence) (s : State Word) : Prop where
  key : MemoryAs s (keyPort seq) 196608 (fun _ => bf plus16)
  value : MemoryAs s (valuePort seq) 131072 (fun _ => bf plus16)

private structure NumericReady (seq : Sequence) (s : State Word) : Prop where
  key : MemoryAs s (CandidateAdjointNarrow.output seq .key) 196608 (fun _ => bf plus16)
  value : MemoryAs s (CandidateAdjointNarrow.output seq .value) 131072 (fun _ => bf plus16)

private abbrev numericBody (seq : Sequence) :=
  slice donorBody (donorOffset seq) 86 ++ slice donorBody (donorOffset seq + 100) 23

private theorem adjoint_layout (seq : Sequence) :
    slice donorBody (CandidateInputAdjoint.KeyPass.offset seq) 4 ++
      (slice donorBody (CandidateAdjointNarrow.offset seq .keyScale) 5 ++
        (slice donorBody (CandidateAdjointNarrow.offset seq .key) 5 ++
          (slice donorBody (CandidateInputAdjoint.ValuePass.offset seq) 4 ++
            slice donorBody (CandidateAdjointNarrow.offset seq .value) 5))) =
      slice donorBody (donorOffset seq + 100) 23 := by cases seq <;> rfl

private theorem score_layout (seq : Sequence) :
    slice donorBody (CandidateGradientCastPass.offset seq .query) 25 ++
      slice donorBody (CandidateGradientScores.offset seq) 61 =
      slice donorBody (donorOffset seq) 86 := by cases seq <;> rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem weight_adjoints (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : CandidateGradientCastPass.Output seq s) (delta : CandidateDeltas.Delta seq s)
    (weights : CandidateDeltas.Rebuilt seq s) :
    ∃ t, Trace (backend rest) former (slice donorBody (donorOffset seq + 100) 23) s t ∧
      NumericReady seq t := by
  obtain ⟨a, keyDot, key32⟩ := CandidateInputAdjoint.KeyPass.execute rest seq s delta casts.query
  have scaleKey : MemoryAs a (CandidateAdjointNarrow.input seq .keyScale) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact key32
  obtain ⟨b, scaledKey, scaled⟩ := CandidateAdjointNarrow.execute rest seq .keyScale a scaleKey
  have narrowKey : MemoryAs b (CandidateAdjointNarrow.input seq .key) 196608 (fun _ => fp zero32) := by
    cases seq <;> exact scaled
  obtain ⟨c, narrowedKey, key⟩ := CandidateAdjointNarrow.execute rest seq .key b narrowKey
  have throughKey := keyDot.concat (scaledKey.concat narrowedKey)
  obtain ⟨d, valueDot, value32⟩ := CandidateInputAdjoint.ValuePass.execute rest seq c
    (keep throughKey (by cases seq <;> decide +kernel) weights)
    (keep throughKey (by cases seq <;> decide +kernel) casts.gradient)
  have narrowValue : MemoryAs d (CandidateAdjointNarrow.input seq .value) 131072 (fun _ => fp zero32) := by
    cases seq <;> exact value32
  obtain ⟨t, narrowedValue, value⟩ := CandidateAdjointNarrow.execute rest seq .value d narrowValue
  have tail := valueDot.concat narrowedValue
  exact ⟨t, pin (keyDot.concat (scaledKey.concat (narrowedKey.concat tail))) (adjoint_layout seq),
    ⟨keep tail (by cases seq <;> decide +kernel) key, value⟩⟩

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem numeric (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : CandidateGradientCastPass.Input s) (normalizers : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (backend rest) former (numericBody seq) s t ∧ NumericReady seq t := by
  obtain ⟨a, casts, words⟩ := CandidateGradientCastPass.execute rest seq s input
  obtain ⟨b, scores, delta, weights, widened⟩ := CandidateDeltas.execute rest seq a words
    (keep casts (by cases seq <;> decide +kernel) normalizers)
  obtain ⟨t, adjoints, partials⟩ := weight_adjoints rest seq b widened delta weights
  exact ⟨t, (pin (casts.concat scores) (score_layout seq)).concat adjoints, partials⟩

private theorem correspond (seq : Sequence) :
    ProgramCorrespondence (names seq) (numericBody seq) (slice targetBody (offset seq) 109) := by
  cases seq
  · exact CandidateFirstBackwardSource.join
      (CandidateFirstBackwardSource.join CandidateFirstBackwardSource.Casts.correspondence
        CandidateFirstBackwardSource.Scores.correspondence)
      (CandidateFirstBackwardSource.join CandidateFirstBackwardSource.Key.correspondence
        CandidateFirstBackwardSource.Value.correspondence)
  · exact CandidateSecondBackwardSource.join
      (CandidateSecondBackwardSource.join CandidateSecondBackwardSource.Casts.correspondence
        CandidateSecondBackwardSource.Scores.correspondence)
      (CandidateSecondBackwardSource.join CandidateSecondBackwardSource.Key.correspondence
        CandidateSecondBackwardSource.Value.correspondence)

private theorem bounded (M : Algebra Word) (seq : Sequence) :
    Transfers M former (sourceBounds (names seq) limits) (numericBody seq) := by
  cases seq
  · exact append (append (CandidateFirstBackwardSource.Casts.bounded M) (CandidateFirstBackwardSource.Scores.bounded M))
      (append (CandidateFirstBackwardSource.Key.bounded M) (CandidateFirstBackwardSource.Value.bounded M))
  · exact append (append (CandidateSecondBackwardSource.Casts.bounded M) (CandidateSecondBackwardSource.Scores.bounded M))
      (append (CandidateSecondBackwardSource.Key.bounded M) (CandidateSecondBackwardSource.Value.bounded M))

private theorem input_at_source {s : State Word} (seq : Sequence) (input : CandidateGradientCastPass.Input s) :
    CandidateGradientCastPass.Input (relabel (names seq).symm s) :=
  ⟨source_memory (names := names seq) (by cases seq <;> decide +kernel) input.query,
   source_memory (names := names seq) (by cases seq <;> decide +kernel) input.key,
   source_memory (names := names seq) (by cases seq <;> decide +kernel) input.value,
   source_memory (names := names seq) (by cases seq <;> decide +kernel) input.gradient,
   source_memory (names := names seq) (by cases seq <;> decide +kernel) input.output⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : CandidateGradientCastPass.Input s) (normalizers : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 109) s t ∧ Ready seq t := by
  let M := backend rest
  obtain ⟨t, ran, result⟩ := numeric rest seq (relabel (names seq).symm s) (input_at_source seq input)
    (source_memory (names := names seq) (by cases seq <;> decide +kernel) normalizers)
  have safe := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M former (sourceBounds (names seq) limits)
    (numericBody seq) (bounded M seq) _ ran.safe
  exact ⟨relabel (names seq) t, (correspond seq).transfer_trace M limits s t ran.ran safe,
    ⟨target_memory (names := names seq) (by cases seq <;> decide +kernel) result.key,
      target_memory (names := names seq) (by cases seq <;> decide +kernel) result.value⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateBackwardPhase
