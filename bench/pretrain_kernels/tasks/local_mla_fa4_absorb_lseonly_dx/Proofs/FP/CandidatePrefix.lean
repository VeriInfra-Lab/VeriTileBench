import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Prelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Rotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidatePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateForwardSource (donorBody targetBody former limits slice)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

abbrev backend := local_mla_fa4_absorb_dx.CandidateScores.backend
private abbrev dxBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody

structure Ready (s : State Word) : Prop where
  operands : local_mla_fa4_absorb_dx.CandidatePrelude.Ready s
  saved : local_mla_fa4_absorb_dx.CandidateSavedState.Saved s

private theorem source : donorBody.take 435 = targetBody.take 435 := rfl
private theorem input_source : dxBody.take 256 = donorBody.take 256 := rfl

private theorem layout (p : List ComputeStmt) :
    slice p 0 80 ++ (slice p 80 106 ++ (slice p 186 70 ++ (slice p 256 87 ++
      (slice p 343 83 ++ (slice p 426 5 ++ slice p 431 4))))) = p.take 435 := by
  unfold slice
  simp only [List.drop_zero]
  rw [← List.drop_drop (i := 5) (j := 426), ← List.take_add,
    ← List.drop_drop (i := 83) (j := 343), ← List.take_add,
    ← List.drop_drop (i := 87) (j := 256), ← List.take_add,
    ← List.drop_drop (i := 70) (j := 186), ← List.take_add,
    ← List.drop_drop (i := 106) (j := 80), ← List.take_add, ← List.take_add]

private theorem caps (M : Algebra Word) : Transfers M former limits (donorBody.take 435) := by
  rw [← layout donorBody]
  exact append (CandidateForwardSource.Prelude.bounded M)
    (append (CandidateForwardSource.Projection.bounded M) (append (CandidateForwardSource.Rotation.bounded M)
      (append (CandidateForwardSource.First.bounded M) (append (CandidateForwardSource.Second.bounded M)
        (append (CandidateForwardSource.Join.bounded M) (CandidateForwardSource.Output.bounded M))))))

private theorem middle : donorBody.take 256 ++ slice donorBody 256 179 = donorBody.take 435 := by
  unfold slice
  rw [← List.take_add]

attribute [local irreducible] Kernels.candidate local_mla_fa4_absorb_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 435) s t ∧ Ready t := by
  let M := backend rest
  let arg := local_mla_fa4_absorb_dx.CandidateScores.argument rest
  obtain ⟨allStates, ran, _⟩ := local_mla_fa4_absorb_fwd.CandidateExecution.execute arg s input
  have allRun : Trace M former donorBody s allStates := ran
  obtain ⟨t, forwardRun, _⟩ := split (pin allRun (List.take_append_drop 435 donorBody).symm)
  obtain ⟨a, first, after⟩ := split (pin forwardRun middle.symm)
  obtain ⟨b, prep, ready⟩ := local_mla_fa4_absorb_dx.CandidatePrelude.execute arg s input
  have prepRun : Trace M local_mla_fa4_absorb_dx.WitnessBounds.bounds (dxBody.take 256) s b := prep
  have saved := local_mla_fa4_absorb_dx.CandidateSaved.retain rest s b input prepRun ready
  have same : b = a := Option.some.inj ((pin prepRun input_source).ran.symm.trans first.ran)
  subst b
  have operands : local_mla_fa4_absorb_dx.CandidatePrelude.Ready t :=
    ⟨keep after (by decide +kernel) ready.queryHeads, keep after (by decide +kernel) ready.queryRotary,
      keep after (by decide +kernel) ready.latentKey, keep after (by decide +kernel) ready.rawKey,
      keep after (by decide +kernel) ready.keyRotary, keep after (by decide +kernel) ready.keyWeight,
      keep after (by decide +kernel) ready.outputWeight⟩
  have packed : local_mla_fa4_absorb_dx.CandidateSavedState.Saved t :=
    ⟨keep after (by decide +kernel) saved.queryInput, keep after (by decide +kernel) saved.queryNorm,
      keep after (by decide +kernel) saved.keyInput, keep after (by decide +kernel) saved.keyNorm,
      keep after (by decide +kernel) saved.queryGain, keep after (by decide +kernel) saved.keyGain,
      keep after (by decide +kernel) saved.queryWeight, keep after (by decide +kernel) saved.queryHeads,
      keep after (by decide +kernel) saved.keyWeight⟩
  exact ⟨t, source ▸ (show Trace M limits (donorBody.take 435) s t from
    ⟨forwardRun.ran, trace M former limits _ (caps M) s forwardRun.safe⟩), ⟨operands, packed⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidatePrefix
