import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateSetup
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateProbabilityTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateReversePass
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateFirstSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateFirstSource.Probabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateFirstSource.Reverse

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateFirstPass

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (configured machine)
open local_mla_fa4_te_rope_nonabsorb_wgrad.Models (candidateDonor candidate_donor)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateFirstSource

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 24000000
attribute [local irreducible] relabel

private abbrev outer := names
private abbrev inner := CandidateScoreTail.names

private theorem read_input {s : State Word} {r q : RegionName} {n : Nat} {w : Nat → Cell Word}
    (same : outer.regions (inner.regions r) = q) (data : MemoryAs s q n w) :
    MemoryAs (relabel inner.symm (relabel outer.symm s)) r n w :=
  source_memory (names := inner) rfl (source_memory (names := outer) same data)

private theorem ready {s : State Word} (input : Prepared "candidate_" s) :
    CandidateScoreTail.Prepared (relabel names.symm s) :=
  ⟨read_input (by decide +kernel) input.input,
   read_input (by decide +kernel) input.queryProjection,
   read_input (by decide +kernel) input.queryGain,
   read_input (by decide +kernel) input.queryHeads,
   read_input (by decide +kernel) input.keyProjection,
   read_input (by decide +kernel) input.keyGain,
   read_input (by decide +kernel) input.keyHeads,
   read_input (by decide +kernel) input.outputWeight⟩

private theorem pieces (p : List ComputeStmt) :
    slice p 80 230 ++ (slice p 310 76 ++ slice p 386 37) = slice p 80 343 := by
  unfold slice
  rw [← List.drop_drop (i := 76) (j := 310), ← List.take_add]
  rw [← List.drop_drop (i := 230) (j := 80), ← List.take_add]

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (upstream : Zero16 s "input1" 131072) :
    ∃ t, Trace (machine rest) limits (targetBody.take 423) s t ∧
      Zero16 t "candidate_vbmm_6" 131072 ∧ Zero32 t "candidate_vbmm_8" 196608 ∧
      Zero32 t "candidate_vmul_21" 131072 ∧
      CandidateProbabilityTail.Ready (relabel names.symm t) ∧ Prepared "candidate_" t := by
  let seed := candidateDonor (configured rest)
  let S := local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.configured seed
  have modelAt := candidate_donor (configured rest)
  obtain ⟨a, front, projected⟩ := CandidateSetup.execute rest s input
  let w := relabel names.symm a
  obtain ⟨b, scores, scoreWords⟩ := CandidateScoreTail.execute S w (ready projected)
  have gradient : Zero16 w "input1" 131072 :=
    source_memory (names := names) (by decide +kernel) (keep front (by decide +kernel) upstream)
  obtain ⟨c, probs, probabilities⟩ := CandidateProbabilityTail.execute S b scoreWords
    (keep scores (by decide +kernel) gradient)
  obtain ⟨d, reverse, outValue, outKey, dProb⟩ := CandidateReversePass.execute seed .later c
    probabilities.laterWeights probabilities.later probabilities.secondQuery probabilities.values probabilities.upstream
  let M := machine rest
  let donorModel := local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.backend seed
  change Trace donorModel _ _ _ _ at scores probs reverse
  have sameBackend : donorModel = M := modelAt
  rw [sameBackend] at scores probs reverse
  have allSource := pin (scores.concat (probs.concat reverse)) (pieces donorBody)
  have moved := transfer M _ _ a d
    (pieces donorBody ▸ pieces targetBody ▸ join Scores.correspondence
      (join Probabilities.correspondence Reverse.correspondence))
    (pieces donorBody ▸ append (Scores.bounded M) (append (Probabilities.bounded M) (Reverse.bounded M)))
    allSource
  have saved : CandidateProbabilityTail.Ready d :=
    { earlier := keep reverse (by decide +kernel) probabilities.earlier
      later := keep reverse (by decide +kernel) probabilities.later
      earlierWeights := keep reverse (by decide +kernel) probabilities.earlierWeights
      laterWeights := keep reverse (by decide +kernel) probabilities.laterWeights
      values := keep reverse (by decide +kernel) probabilities.values
      upstream := keep reverse (by decide +kernel) probabilities.upstream
      firstQuery := keep reverse (by decide +kernel) probabilities.firstQuery
      secondQuery := keep reverse (by decide +kernel) probabilities.secondQuery
      firstKey := keep reverse (by decide +kernel) probabilities.firstKey
      secondKey := keep reverse (by decide +kernel) probabilities.secondKey
      queryRaw := keep reverse (by decide +kernel) probabilities.queryRaw
      keyRaw := keep reverse (by decide +kernel) probabilities.keyRaw
      queryInverse := keep reverse (by decide +kernel) probabilities.queryInverse
      keyInverse := keep reverse (by decide +kernel) probabilities.keyInverse
      normalizedKey := keep reverse (by decide +kernel) probabilities.normalizedKey }
  have redo : relabel names.symm (relabel names d) = d :=
    relabel_inverse names.symm d
  exact ⟨relabel names d, concatenate_prefix (body := targetBody) (offset := 80) (count := 343) front moved,
    target_memory (names := names) (by decide +kernel) outValue,
    target_memory (names := names) (by decide +kernel) outKey,
    target_memory (names := names) (by decide +kernel) dProb, redo.symm ▸ saved,
    ⟨keep moved (by decide +kernel) projected.input,
     keep moved (by decide +kernel) projected.queryProjection,
     keep moved (by decide +kernel) projected.queryGain,
     keep moved (by decide +kernel) projected.queryHeads,
     keep moved (by decide +kernel) projected.keyProjection,
     keep moved (by decide +kernel) projected.keyGain,
     keep moved (by decide +kernel) projected.keyHeads,
     keep moved (by decide +kernel) projected.outputWeight⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateFirstPass
