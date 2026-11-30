import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateLate
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkEarly.Block

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine configured)
open local_mla_fa4_te_rope_nonabsorb_wgrad.Models (candidateDonor candidate_donor)

noncomputable section
set_option maxRecDepth 46000
set_option maxHeartbeats 30000000
attribute [local irreducible] relabel

private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := BufferBounds.bounds
private abbrev slice (offset width : Nat) := (body.drop offset).take width

private theorem body_length : body.take 882 = body := rfl

theorem earlier (rest : Algebra Word) (s : State Word) (input : CandidateLate.EarlierInputs s)
    (keyWeights : CandidateQuery.Keys s "candidate_vto_copy_23") :
    ∃ t, Trace (machine rest) caps (slice 487 46) s t ∧
      Zero16 t "candidate_vbmm_10" 131072 ∧ Zero32 t "candidate_vbmm_12" 196608 ∧
      Zero32 t "candidate_vbmm_13" 196608 := by
  let names := CandidateSinkEarly.names
  let seed := candidateDonor (configured rest)
  let donor := relabel names.symm s
  obtain ⟨a, ra, value, key, gradient⟩ := CandidateGradient.earlier seed donor
    (source_memory (names := names) (by decide +kernel) input.weights)
    (source_memory (names := names) (by decide +kernel) input.probability)
    (source_memory (names := names) (by decide +kernel) input.values)
    (source_memory (names := names) (by decide +kernel) input.upstream)
    (source_memory (names := names) (by decide +kernel) input.query)
  have engine : local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.backend seed = machine rest :=
    candidate_donor (configured rest)
  rw [engine] at ra
  let b := relabel names a
  have ran := CandidateSinkEarly.Block.transport (machine rest) s a ra
  have dscore : Zero32 b "candidate_vmul_23" 131072 :=
    target_memory (names := names) (by decide +kernel) gradient
  obtain ⟨t, rt, observed⟩ := CandidateQuery.earlier rest b dscore
    (keep ran (by decide +kernel) keyWeights)
  exact ⟨t, next 487 42 4 ran rt,
    keep rt (by decide +kernel) (target_memory (names := names) (by decide +kernel) value),
    keep rt (by decide +kernel) (target_memory (names := names) (by decide +kernel) key),
    observed⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : Zero16 s "input1" 131072) :
    ∃ t, Trace (machine rest) caps body s t ∧ t.mem "out" 0 = bf plus16 := by
  let seed := candidateDonor (configured rest)
  let base := local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.configured seed
  obtain ⟨a, ra, prepared⟩ := CandidateFront.execute base s input
  change Trace (local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.backend seed) _ _ _ _ at ra
  rw [candidate_donor (configured rest)] at ra
  obtain ⟨b, rb, early, placed⟩ := CandidateLate.execute rest a prepared (keep ra (by decide +kernel) gradient)
  obtain ⟨c, rc, earlyValue, earlyKey, earlyQuery⟩ := earlier rest b early (keep rb (by decide +kernel) prepared.firstKey)
  have reverse := next 320 167 46 rb rc
  let names := CandidateRemainderSource.names
  have value : local_mla_fa4_nonabsorb_dx.CandidatePlacement.Placed (relabel names.symm c) :=
    ⟨source_memory (names := names) (by decide +kernel) (keep rc (by decide +kernel) placed.values),
     source_memory (names := names) (by decide +kernel) (keep rc (by decide +kernel) placed.keys),
     source_memory (names := names) (by decide +kernel) (keep rc (by decide +kernel) placed.queries)⟩
  have front : local_mla_fa4_nonabsorb_dx.CandidateEarlier.Result (relabel names.symm c) :=
    ⟨source_memory (names := names) (by decide +kernel) earlyValue,
     source_memory (names := names) (by decide +kernel) earlyKey,
     source_memory (names := names) (by decide +kernel) earlyQuery⟩
  have saved : local_mla_fa4_nonabsorb_dx.CandidateExecution.Saved (relabel names.symm c) :=
    ⟨⟨source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.tokens),
       source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.queryProjection),
       source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.queryGamma),
       source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.queryHeads),
       source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.keyProjection),
       source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.keyGamma),
       source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.keyHeads),
       source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.projected.outputWeights)⟩,
     source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.queryRaw),
     source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.keyRaw),
     source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.queryInverse),
     source_memory (names := names) (by decide +kernel) (keep reverse (by decide +kernel) prepared.keyInverse)⟩
  obtain ⟨t, rt, outcome⟩ := CandidateFinish.execute rest c value front saved
  have actual := concatenate_prefix (body := body) (offset := 320) (count := 562) ra
    (next 320 213 349 reverse rt)
  exact ⟨t, body_length ▸ actual, outcome⟩

#axiomsClean earlier
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateExecution
