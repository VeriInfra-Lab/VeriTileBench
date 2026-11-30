import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.SignedKeyGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateBackwardSegments
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.CandidateWrite
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateTail

open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane32 one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward (backend configured)
open local_mla_fa4_nonabsorb_sink_wgrad.CandidateValueDots (Half)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackwardSegments
open DonorCandidateProbabilities (Probability)
open StandardPack (Head32 keep32)
open DonorCandidateScores (at_wide)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open CandidateProbabilityWords (narrowed)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

private abbrev limits := local_mla_fa4_nonabsorb_wgrad.WitnessInput.bounds
private abbrev body := local_mla_fa4_nonabsorb_wgrad.Kernels.candidate.surfaceBody

private theorem pass_layout (half : Half) :
    slice (valueStart half) 4 ++ (slice (scoreStart half) 4 ++
      (slice (CandidateProbabilityAdjoint.first half) 25 ++ slice (keyStart half) 4)) =
      slice (valueStart half) 37 := by
  cases half <;> rfl

private def signedHalf : Half → SignedKeyGradient.Half
  | .later => .later
  | .earlier => .earlier

private theorem signed_keys (rest : Algebra Word) (half : Half) (s : State Word)
    (query : Head32 s (queryRegion half) 196608 Bool.true)
    (gradient : Zero32 s (CandidateProbabilityAdjoint.output half) 131072) :
    ∃ t, Trace (backend rest) limits (slice (keyStart half) 4) s t ∧ Zero32 t (keyOutput half) 196608 := by
  let names := CandidateBackwardSource.names
  let mapped := signedHalf half
  have queryName : names.symm.regions (queryRegion half) = mapped.query := by cases half <;> decide +kernel
  have gradientName : names.regions mapped.gradient = CandidateProbabilityAdjoint.output half := by
    cases half <;> decide +kernel
  obtain ⟨t, ran, found⟩ := SignedKeyGradient.execute
    (local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.arithmetic rest)
    mapped (relabel names.symm s)
    (at_wide (m := names.symm) queryName query) (source_memory (names := names) gradientName gradient)
  have executed : Trace (backend rest) limits (slice (keyStart half) 4) s (relabel names t) := by
    cases half
    · exact CandidateBackwardSource.LaterKey.transport (backend rest) s t ran
    · exact CandidateBackwardSource.EarlierKey.transport (backend rest) s t ran
  have destination : names.regions mapped.output = keyOutput half := by cases half <;> decide +kernel
  exact ⟨relabel names t, executed, target_memory (names := names) destination found⟩

attribute [local irreducible] local_mla_fa4_nonabsorb_wgrad.Kernels.candidate in
private theorem reverse (rest : Algebra Word) (half : Half) (s : State Word)
    (weights : MemoryAs s (valueInput half) 131072 narrowed)
    (probs : Probability s (CandidateProbabilityAdjoint.probabilities half))
    (query : Head32 s (queryRegion half) 196608 Bool.true)
    (values : Zero16 s "candidate_vbmm_1" 262144) (upstream : Zero16 s "candidate_vmm_4" 262144) :
    ∃ t, Trace (backend rest) limits (slice (valueStart half) 37) s t ∧
      Zero16 t (valueOutput half) 131072 ∧ Zero32 t (keyOutput half) 196608 := by
  obtain ⟨a, v, vWord⟩ := value rest half s weights upstream
  obtain ⟨b, d, dWord⟩ := score rest half a
    (keep v (by cases half <;> decide +kernel) upstream)
    (keep v (by cases half <;> decide +kernel) values)
  have before := v.concat d
  obtain ⟨c, aTrace, aWord⟩ := CandidateProbabilityAdjoint.forward rest half b dWord
    (keep before (by cases half <;> decide +kernel) probs)
  have through := before.concat aTrace
  obtain ⟨t, k, kWord⟩ := signed_keys rest half c
    (keep32 through (by cases half <;> decide +kernel) query) aWord
  exact ⟨t, pin (v.concat (d.concat (aTrace.concat k))) (pass_layout half),
    keep (d.concat (aTrace.concat k)) (by cases half <;> decide +kernel) vWord, kWord⟩

private theorem finish_layout :
    slice 386 37 ++ (slice 423 15 ++ (slice 438 37 ++ body.drop 475)) = body.drop 386 := rfl

attribute [local irreducible] local_mla_fa4_nonabsorb_wgrad.Kernels.candidate relabel in
/-- Reverse the two attention panels and write one weight-gradient tile. -/
theorem execute (rest : Algebra Word) (b : State Word)
    (ready : DonorCandidateProbabilities.Ready b) :
    ∃ t, Trace (backend rest) limits (body.drop 386) b t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨c, later, laterValues, laterKeys⟩ := reverse rest .later b
    ready.laterWeights ready.later ready.secondQuery ready.values ready.upstream
  obtain ⟨d, placed, valuesAtD, keysAtD⟩ := scatter rest c laterValues laterKeys
  have toEarlier := later.concat placed
  obtain ⟨e, earlier, earlierValues, earlierKeys⟩ := reverse rest .earlier d
    (keep toEarlier (by decide +kernel) ready.earlierWeights)
    (keep toEarlier (by decide +kernel) ready.earlier)
    (keep32 toEarlier (by decide +kernel) ready.firstQuery)
    (keep toEarlier (by decide +kernel) ready.values)
    (keep toEarlier (by decide +kernel) ready.upstream)
  let names := CandidateBackwardSource.names
  have forOutput : local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.Both (relabel names.symm e) :=
    ⟨source_memory (names := names) (source := "candidate_vslice_backward_1") (by decide +kernel)
       (keep earlier (by decide +kernel) valuesAtD),
     source_memory (names := names) (source := "candidate_vslice_backward_2") (by decide +kernel)
       (keep earlier (by decide +kernel) keysAtD),
     source_memory (names := names) (source := "candidate_vbmm_9") (by decide +kernel) earlierValues,
     source_memory (names := names) (source := "candidate_vbmm_11") (by decide +kernel) earlierKeys,
     source_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel)
       (keep (toEarlier.concat earlier) (by decide +kernel) ready.normalizedKey)⟩
  obtain ⟨t, finish, found⟩ := CandidateWrite.execute rest e forOutput
  have tail := pin (later.concat (placed.concat (earlier.concat finish))) finish_layout
  exact ⟨t, tail, found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorCandidateTail
