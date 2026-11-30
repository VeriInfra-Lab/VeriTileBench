import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateBackwardPhase
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateJoinSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateJoinSource.Value

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateBackward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateJoinSource (targetBody limits slice names)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 13000000

structure Ready (s : State Word) : Prop where
  key : MemoryAs s "candidate_vcat_8" 393216 (fun _ => bf plus16)
  value : MemoryAs s "candidate_vcat_9" 262144 (fun _ => bf plus16)
  latentKey : MemoryAs s "candidate_vto_copy_20" 131072
    (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

attribute [local irreducible] relabel in
private theorem join_key (rest : Algebra Word) (s : State Word)
    (first : CandidateBackwardPhase.Ready .first s) (second : CandidateBackwardPhase.Ready .second s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 644 5) s t ∧
      MemoryAs t "candidate_vcat_8" 393216 (fun _ => bf plus16) := by
  obtain ⟨t, ran, found⟩ := CandidateGradientJoin.execute rest .key (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) first.key)
    (source_memory (names := names) (by decide +kernel) second.key)
  exact ⟨relabel names t, CandidateJoinSource.Key.transport (backend rest) s t ran,
    target_memory (names := names) (by decide +kernel) found⟩

attribute [local irreducible] relabel in
private theorem join_value (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s (CandidateBackwardPhase.valuePort .first) 131072 (fun _ => bf plus16))
    (second : MemoryAs s (CandidateBackwardPhase.valuePort .second) 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 649 5) s t ∧
      MemoryAs t "candidate_vcat_9" 262144 (fun _ => bf plus16) := by
  obtain ⟨t, ran, found⟩ := CandidateGradientJoin.execute rest .value (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) first)
    (source_memory (names := names) (by decide +kernel) second)
  exact ⟨relabel names t, CandidateJoinSource.Value.transport (backend rest) s t ran,
    target_memory (names := names) (by decide +kernel) found⟩

private theorem layout :
    slice targetBody 426 109 ++
      (slice targetBody 535 109 ++ (slice targetBody 644 5 ++ slice targetBody 649 5)) =
      slice targetBody 426 228 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (forward : CandidateForward.Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 426 228) s t ∧ Ready t := by
  have normalizers := CandidateGradientNormalizeWords.normalizers s forward.normalizers
  have inputs : CandidateGradientCastPass.Input s :=
    ⟨forward.query, forward.key, forward.values, forward.upstream, forward.joinedValues⟩
  obtain ⟨a, first, firstResults⟩ := CandidateBackwardPhase.execute rest .first s inputs normalizers
  have again : CandidateGradientCastPass.Input a :=
    ⟨keep first (by decide +kernel) inputs.query, keep first (by decide +kernel) inputs.key,
     keep first (by decide +kernel) inputs.value, keep first (by decide +kernel) inputs.gradient,
     keep first (by decide +kernel) inputs.output⟩
  obtain ⟨b, second, secondResults⟩ :=
    CandidateBackwardPhase.execute rest .second a again (keep first (by decide +kernel) normalizers)
  have firstAtB : CandidateBackwardPhase.Ready .first b :=
    ⟨keep second (by decide +kernel) firstResults.key, keep second (by decide +kernel) firstResults.value⟩
  obtain ⟨c, keys, key⟩ := join_key rest b firstAtB secondResults
  obtain ⟨t, values, value⟩ := join_value rest c
    (keep keys (by decide +kernel) firstAtB.value) (keep keys (by decide +kernel) secondResults.value)
  have ran := pin (first.concat (second.concat (keys.concat values))) layout
  exact ⟨t, ran, ⟨keep values (by decide +kernel) key, value, keep ran (by decide +kernel) forward.latentKey⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateBackward
