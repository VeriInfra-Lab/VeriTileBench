import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateFront
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkLate.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkPlacement.Block

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateLate

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_wgrad.CandidateProbabilityCasts (Weights)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine configured)
open local_mla_fa4_te_rope_nonabsorb_wgrad.Models (candidateDonor candidate_donor)
open local_mla_fa4_nonabsorb_sink_wgrad

noncomputable section
set_option maxRecDepth 35500
set_option maxHeartbeats 22500000
attribute [local irreducible] relabel

private abbrev body := local_mla_fa4_nonabsorb_sink_dx.Kernels.candidate.surfaceBody
private abbrev caps := local_mla_fa4_nonabsorb_sink_dx.BufferBounds.bounds
private abbrev slice (offset width : Nat) := (body.drop offset).take width

structure EarlierInputs (s : State Word) : Prop where
  weights : Weights s "candidate_vto_copy_25"
  probability : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell
  values : Zero16 s "candidate_vbmm_1" 262144
  upstream : Zero16 s "candidate_vmm_4" 262144
  query : MemoryAs s "candidate_vto_copy_22" 196608
    (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))

structure Placed (s : State Word) : Prop where
  values : Zero16 s "candidate_vslice_backward_1" 262144
  keys : Zero16 s "candidate_vslice_backward_2" 393216
  queries : Zero16 s "candidate_vslice_backward_3" 393216

private theorem score_input (s : State Word) (input : CandidateFront.Ready s) :
    CandidateScores.Ready (relabel CandidateSinkLate.names.symm s) := by
  let names := CandidateSinkLate.names
  exact ⟨source_memory (names := names) (by decide +kernel) input.sink,
    source_memory (names := names) (by decide +kernel) input.scores,
    source_memory (names := names) (by decide +kernel) input.values,
    source_memory (names := names) (by decide +kernel) input.query,
    source_memory (names := names) (by decide +kernel) input.keys,
    source_memory (names := names) (by decide +kernel) input.projected.outputWeights,
    source_memory (names := names) (by decide +kernel) input.normalizedKey,
    source_memory (names := names) (by decide +kernel) input.firstQuery⟩

private theorem normalized (rest : Algebra Word) (s : State Word) (input : CandidateFront.Ready s)
    (gradient : Zero16 s "input1" 131072) :
    ∃ t, Trace (machine rest) caps (slice 320 138) s t ∧ EarlierInputs t ∧
      Zero16 t "candidate_vbmm_6" 131072 ∧ Zero32 t "candidate_vbmm_8" 196608 ∧
      Zero32 t "candidate_vmul_22" 131072 ∧ CandidateQuery.Keys t "candidate_vto_copy_27" := by
  let names := CandidateSinkLate.names
  let seed := candidateDonor (configured rest)
  let donorModel := CandidateBackward.backend seed
  let S := CandidateBackward.configured seed
  obtain ⟨a, ra, probabilities, key⟩ := CandidateProbability.execute S (relabel names.symm s)
    (score_input s input) (source_memory (names := names) (by decide +kernel) gradient)
  obtain ⟨t, backward, laterValue, laterKey, derivative⟩ := CandidateGradient.later seed a probabilities
  change Trace donorModel _ _ _ _ at ra backward
  have engine : donorModel = machine rest := candidate_donor (configured rest)
  rw [engine] at ra backward
  have actual := CandidateSinkLate.Block.transport (machine rest) s t
    (next 320 96 42 ra backward)
  refine ⟨relabel names t, actual, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact target_memory (names := names) (by decide +kernel)
      (keep backward (by decide +kernel) probabilities.earlierWeights)
  · exact target_memory (names := names) (by decide +kernel)
      (keep backward (by decide +kernel) probabilities.earlier)
  · exact target_memory (names := names) (by decide +kernel)
      (keep backward (by decide +kernel) probabilities.values)
  · exact target_memory (names := names) (by decide +kernel)
      (keep backward (by decide +kernel) probabilities.upstream)
  · exact target_memory (names := names) (by decide +kernel)
      (keep backward (by decide +kernel) probabilities.firstQuery)
  · exact target_memory (names := names) (by decide +kernel) laterValue
  · exact target_memory (names := names) (by decide +kernel) laterKey
  · exact target_memory (names := names) (by decide +kernel) derivative
  · exact target_memory (names := names) (target := "candidate_vto_copy_27") (by decide +kernel)
      (keep backward (by decide +kernel) key)

private theorem place (rest : Algebra Word) (s : State Word)
    (values : Zero16 s "candidate_vbmm_6" 131072) (keys : Zero32 s "candidate_vbmm_8" 196608) :
    ∃ t, Trace (machine rest) caps (slice 462 15) s t ∧
      Zero16 t "candidate_vslice_backward_1" 262144 ∧ Zero16 t "candidate_vslice_backward_2" 393216 := by
  let names := CandidateSinkPlacement.names
  let seed := candidateDonor (configured rest)
  obtain ⟨t, rt, value, key⟩ := CandidateGradient.place seed (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) values)
    (source_memory (names := names) (by decide +kernel) keys)
  have engine : CandidateBackward.backend seed = machine rest := candidate_donor (configured rest)
  rw [engine] at rt
  exact ⟨relabel names t, CandidateSinkPlacement.Block.transport (machine rest) s t rt,
    target_memory (names := names) (by decide +kernel) value,
    target_memory (names := names) (by decide +kernel) key⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateFront.Ready s)
    (gradient : Zero16 s "input1" 131072) :
    ∃ t, Trace (machine rest) caps (slice 320 167) s t ∧ EarlierInputs t ∧ Placed t := by
  obtain ⟨a, ra, saved, values, keys, dscore, queryWeights⟩ := normalized rest s input gradient
  obtain ⟨b, rb, query⟩ := CandidateQuery.later rest a dscore queryWeights
  obtain ⟨c, rc, v, k⟩ := place rest b
    (keep rb (by decide +kernel) values) (keep rb (by decide +kernel) keys)
  obtain ⟨t, rt, q⟩ := CandidateQuery.place rest c (keep rc (by decide +kernel) query)
  have tail := next 458 4 15 rb rc
  have tail := next 458 19 10 tail rt
  exact ⟨t, next 320 138 29 ra tail,
    ⟨keep tail (by decide +kernel) saved.weights, keep tail (by decide +kernel) saved.probability,
     keep tail (by decide +kernel) saved.values, keep tail (by decide +kernel) saved.upstream,
     keep tail (by decide +kernel) saved.query⟩,
    ⟨keep rt (by decide +kernel) v, keep rt (by decide +kernel) k, q⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateLate
