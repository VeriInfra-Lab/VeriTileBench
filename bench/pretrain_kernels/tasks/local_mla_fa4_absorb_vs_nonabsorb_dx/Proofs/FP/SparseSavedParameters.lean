import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateSavedState
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateKeySaved
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateQuerySaved

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceStart
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparsePrefixReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseSavedParameters

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)


open CandidateSavedState (Saved)

open RegisterRenaming
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
noncomputable section

private abbrev body := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev slice (xs : List ComputeStmt) (i n : Nat) := (xs.drop i).take n
private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word} (walk : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (known : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i hi => (preserved M r i _ frame s t walk.ran).trans (known i hi)


set_option maxRecDepth 27000
set_option maxHeartbeats 10000000

private theorem model_agreement (rest : Algebra Word) :
    CandidateScores.backend rest = arithmetic (withLog rest) := by
  change local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums (withLog rest)) = _
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  exact local_mla_fa4_absorb_sink_dsink.ReferenceOutput.normalization_backend (withKeyWidth (withLog rest))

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

private theorem sameQuery : slice body 80 34 =
    (local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody.drop 80).take 34 := rfl

private theorem sameKey : slice body 145 26 =
    (local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody.drop 145).take 26 := rfl

attribute [local irreducible] local_mla_fa4_absorb_fwd.Kernels.candidate in
theorem retain (rest : Algebra Word) (s t : State Word) (input : Inputs s)
    (whole : Trace (CandidateScores.backend rest) limits (body.take 256) s t)
    (ready : SparseQueryComputation.Ready t) : Saved t := by
  obtain ⟨p, prep, packed⟩ := SparseCandidateStart.prepare
    (withKeyWidth (CandidateScores.argument rest)) s input
  have before : run (CandidateScores.backend rest) (body.take 80) s = some p :=
    prep.ran
  have prepared := after_known before (pin whole first_cut.symm)
  let engine := withLog rest
  obtain ⟨q, queryPart, query, queryInv⟩ := CandidateQuerySaved.execute engine p
    packed.tokens packed.queryWeight
  have matchQuery : run (CandidateScores.backend rest) (slice body 80 34) p = some q := by
    rw [model_agreement, sameQuery]
    exact queryPart.ran
  have afterQuery := after_known matchQuery (pin prepared query_cut.symm)
  obtain ⟨k, afterKeyProjection⟩ := split (pin afterQuery key_projection_cut.symm)
  have latent : MemoryAs k "candidate_vmm_2" 147456 _ := fun i hi =>
    (preserved (CandidateScores.backend rest) "candidate_vmm_2" i _ (by decide +kernel)
      k t afterKeyProjection.ran).symm.trans (ready.rotation.raw i hi)
  obtain ⟨v, keyPart, key, keyInv⟩ := CandidateKeySaved.execute engine k latent
  have matchKey : run (CandidateScores.backend rest) (slice body 145 26) k = some v := by
    rw [model_agreement, sameKey]
    exact keyPart.ran
  have afterKey := after_known matchKey (pin afterKeyProjection key_cut.symm)
  exact ⟨keep afterQuery (by decide +kernel) query, keep afterQuery (by decide +kernel) queryInv,
    keep afterKey (by decide +kernel) key, keep afterKey (by decide +kernel) keyInv,
    keep prepared (by decide +kernel) packed.queryGain, keep prepared (by decide +kernel) packed.keyGain,
    keep prepared (by decide +kernel) packed.queryWeight, keep prepared (by decide +kernel) packed.queryHeads,
    keep prepared (by decide +kernel) packed.keyWeight⟩

#axiomsClean retain
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseSavedParameters
