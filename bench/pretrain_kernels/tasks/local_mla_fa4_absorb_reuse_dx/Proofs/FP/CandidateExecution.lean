import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateTailSource.Tail
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateTailSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateTailSource (slice donorBody targetBody former limits names)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 17500000

open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_absorb_dx.CandidateSavedState (Saved)
open local_mla_fa4_absorb_dx.CandidatePrelude (HeadWeights)

abbrev backend := local_mla_fa4_absorb_dx.CandidateExecution.backend
private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))

private theorem saved_at_source {s : State Word} (data : Saved s) : Saved (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) data.queryInput,
    source_memory (names := names) (by decide +kernel) data.queryNorm,
    source_memory (names := names) (by decide +kernel) data.keyInput,
    source_memory (names := names) (by decide +kernel) data.keyNorm,
    source_memory (names := names) (by decide +kernel) data.queryGain,
    source_memory (names := names) (by decide +kernel) data.keyGain,
    source_memory (names := names) (by decide +kernel) data.queryWeight,
    source_memory (names := names) (by decide +kernel) data.queryHeads,
    source_memory (names := names) (by decide +kernel) data.keyWeight⟩

private theorem donor_layout :
    slice donorBody 687 124 ++ slice donorBody 811 180 = donorBody.drop 687 := rfl

private theorem target_layout :
    slice targetBody 749 124 ++ slice targetBody 873 180 = targetBody.drop 749 := rfl

attribute [local irreducible] relabel Kernels.candidate in
private theorem output (rest : Algebra Word) (s : State Word)
    (gradient : CandidateBackward.Joined s) (saved : Saved s) (weights : HeadWeights s) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 749) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨t, ran, word⟩ := local_mla_fa4_absorb_lseonly_dx.CandidateExecution.numeric rest (relabel names.symm s)
    ⟨source_memory (names := names) rfl gradient.query,
      source_memory (names := names) rfl gradient.key, source_memory (names := names) rfl gradient.value⟩
    (saved_at_source saved) (source_memory (names := names) (by decide +kernel) weights)
  have binding : ProgramCorrespondence names (donorBody.drop 687) (targetBody.drop 749) := by
    rw [← donor_layout, ← target_layout]
    exact CandidateTailSource.join CandidateTailSource.Rotary.correspondence CandidateTailSource.Tail.correspondence
  have caps : Transfers M former (sourceBounds names limits) (donorBody.drop 687) := by
    rw [← donor_layout]
    exact append (CandidateTailSource.Rotary.bounded M) (CandidateTailSource.Tail.bounded M)
  exact ⟨relabel names t, CandidateTailSource.transfer M _ _ s t binding caps ran,
    (relabel_mem names t "out" 0).trans word⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) (gradient : CandidateProjections.Previous s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let config := (configured rest)
  obtain ⟨a, prep, initial, saved, prepared⟩ := CandidatePreparation.execute config s input
  obtain ⟨b, attended, heads, logs⟩ := CandidateAttention.execute config a prepared
  have remaining : CandidatePreparation.Setup b :=
    ⟨keep attended (by decide +kernel) initial.queryHeads,
      keep attended (by decide +kernel) initial.queryRotary,
      keep attended (by decide +kernel) initial.latentKey,
      keep attended (by decide +kernel) initial.rawKey,
      keep attended (by decide +kernel) initial.keyRotary,
      keep attended (by decide +kernel) initial.keyWeight,
      keep attended (by decide +kernel) initial.outputWeight⟩
  obtain ⟨c, projections, operands⟩ := CandidateProjections.execute config b remaining
    (keep attended (by decide +kernel) (keep prep (by decide +kernel) gradient))
  obtain ⟨d, adjoints, adjoint⟩ := CandidateBackward.execute config c operands
    (keep projections (by decide +kernel) heads) (keep projections (by decide +kernel) logs)
  have throughAttention := concatenate_prefix (body := targetBody) (offset := 260) (count := 202) prep attended
  have throughProjection := concatenate_prefix (body := targetBody) (offset := 462) (count := 26)
    throughAttention projections
  have done := concatenate_prefix (body := targetBody) (offset := 488) (count := 261) throughProjection adjoints
  have afterPrep := attended.concat (projections.concat adjoints)
  have retained : Saved d :=
    ⟨keep afterPrep (by decide +kernel) saved.queryInput, keep afterPrep (by decide +kernel) saved.queryNorm,
      keep afterPrep (by decide +kernel) saved.keyInput, keep afterPrep (by decide +kernel) saved.keyNorm,
      keep afterPrep (by decide +kernel) saved.queryGain, keep afterPrep (by decide +kernel) saved.keyGain,
      keep afterPrep (by decide +kernel) saved.queryWeight, keep afterPrep (by decide +kernel) saved.queryHeads,
      keep afterPrep (by decide +kernel) saved.keyWeight⟩
  obtain ⟨t, finished, word⟩ := output rest d adjoint retained (keep afterPrep (by decide +kernel) initial.keyWeight)
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 749) done finished, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateExecution
