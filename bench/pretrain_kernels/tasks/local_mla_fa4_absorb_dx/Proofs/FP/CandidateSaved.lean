import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateSavedState
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateKeySaved
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateQuerySaved

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateSaved

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateProjections (keep)
open CandidateScoreSource (body limits slice)
open CandidateSavedState (Saved)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 10000000

private theorem model_agreement (rest : Algebra Word) :
    CandidateScores.backend rest = arithmetic (withLog rest) := by
  change local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums (withLog rest)) = _
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  exact local_mla_fa4_absorb_sink_dsink.ReferenceOutput.normalization_backend (withKeyWidth (withLog rest))

private theorem preparation_source :
    local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.take 80 = body.take 80 := rfl

private theorem first_cut :
    body.take 80 ++ slice body 80 176 = body.take 256 := rfl

private theorem query_cut :
    slice body 80 34 ++ slice body 114 142 = slice body 80 176 := rfl

private theorem key_projection_cut :
    slice body 114 31 ++ slice body 145 111 = slice body 114 142 := rfl

private theorem key_cut :
    slice body 145 26 ++ slice body 171 85 = slice body 145 111 := rfl

private theorem after_known {M : Algebra Word} {s a t : State Word} {before after : List ComputeStmt}
    (first : run M before s = some a) (whole : Trace M limits (before ++ after) s t) :
    Trace M limits after a t := by
  have ran := whole.ran
  rw [run_append, first, Option.bind_some] at ran
  exact ⟨ran, ((Safety.traceSafeList_append M limits before after s).mp whole.safe).2 a first⟩

private theorem split {M : Algebra Word} {s t : State Word} {before after : List ComputeStmt}
    (whole : Trace M limits (before ++ after) s t) :
    ∃ a, Trace M limits after a t := by
  have ran := whole.ran
  rw [run_append] at ran
  cases first : run M before s with
  | none => simp [first] at ran
  | some a => exact ⟨a, after_known first whole⟩

attribute [local irreducible] Kernels.candidate local_mla_fa4_absorb_fwd.Kernels.candidate in
theorem retain (rest : Algebra Word) (s t : State Word) (input : Inputs s)
    (whole : Trace (CandidateScores.backend rest) limits (body.take 256) s t)
    (ready : CandidatePrelude.Ready t) : Saved t := by
  obtain ⟨p, prep, packed⟩ := local_mla_fa4_absorb_fwd.ProjectionCandidate.execute
    (withKeyWidth (CandidateScores.argument rest)) s input
  have before : run (CandidateScores.backend rest) (body.take 80) s = some p :=
    preparation_source ▸ prep.ran
  have prepared := after_known before (pin whole first_cut.symm)
  let engine := withLog rest
  obtain ⟨q, queryPart, query, queryInv⟩ := CandidateQuerySaved.execute engine p
    packed.tokens packed.queryWeight
  have matchQuery : Trace (CandidateScores.backend rest) limits (slice body 80 34) p q := by
    rw [model_agreement]
    exact queryPart
  have afterQuery := after_known matchQuery.ran (pin prepared query_cut.symm)
  obtain ⟨k, afterKeyProjection⟩ := split (pin afterQuery key_projection_cut.symm)
  have latent : MemoryAs k "candidate_vmm_2" 147456 _ := fun i hi =>
    (preserved (CandidateScores.backend rest) "candidate_vmm_2" i _ (by decide +kernel)
      k t afterKeyProjection.ran).symm.trans (ready.rawKey i hi)
  obtain ⟨v, keyPart, key, keyInv⟩ := CandidateKeySaved.execute engine k latent
  have matchKey : Trace (CandidateScores.backend rest) limits (slice body 145 26) k v := by
    rw [model_agreement]
    exact keyPart
  have afterKey := after_known matchKey.ran (pin afterKeyProjection key_cut.symm)
  exact ⟨keep afterQuery (by decide +kernel) query, keep afterQuery (by decide +kernel) queryInv,
    keep afterKey (by decide +kernel) key, keep afterKey (by decide +kernel) keyInv,
    keep prepared (by decide +kernel) packed.queryGain, keep prepared (by decide +kernel) packed.keyGain,
    keep prepared (by decide +kernel) packed.queryWeight, keep prepared (by decide +kernel) packed.queryHeads,
    keep prepared (by decide +kernel) packed.keyWeight⟩

#axiomsClean retain
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateSaved
