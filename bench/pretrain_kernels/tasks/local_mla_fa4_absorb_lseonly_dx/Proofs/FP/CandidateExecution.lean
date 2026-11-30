import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateLateSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateLateSource.Tail
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardOutputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateLateSource (slice donorBody targetBody former limits names join transfer)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 17000000

private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))
abbrev backend := local_mla_fa4_absorb_dx.CandidateExecution.backend

private abbrev Joined := local_mla_fa4_absorb_dx.CandidateBackward.Joined
private abbrev Saved := CandidateSavedState.Saved
private abbrev Coefficients := CandidatePrelude.HeadWeights

private theorem seed_joined {s : State Word} (ready : Joined s) : Joined (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) ready.query,
    source_memory (names := names) (by decide +kernel) ready.key,
    source_memory (names := names) (by decide +kernel) ready.value⟩

private theorem seed_saved {s : State Word} (saved : Saved s) : Saved (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) saved.queryInput,
    source_memory (names := names) (by decide +kernel) saved.queryNorm,
    source_memory (names := names) (by decide +kernel) saved.keyInput,
    source_memory (names := names) (by decide +kernel) saved.keyNorm,
    source_memory (names := names) (by decide +kernel) saved.queryGain,
    source_memory (names := names) (by decide +kernel) saved.keyGain,
    source_memory (names := names) (by decide +kernel) saved.queryWeight,
    source_memory (names := names) (by decide +kernel) saved.queryHeads,
    source_memory (names := names) (by decide +kernel) saved.keyWeight⟩

private theorem layout_donor :
    slice donorBody 687 124 ++ slice donorBody 811 180 = donorBody.drop 687 := rfl

private theorem layout_target :
    slice targetBody 821 124 ++ slice targetBody 945 180 = targetBody.drop 821 := rfl

private theorem layout_arithmetic :
    slice donorBody 687 124 ++ donorBody.drop 811 = donorBody.drop 687 := by
  unfold slice
  rw [← List.drop_drop (i := 124) (j := 687), List.take_append_drop]

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
theorem numeric (rest : Algebra Word) (s : State Word)
    (joined : Joined s) (saved : Saved s) (coefficients : Coefficients s) :
    ∃ t, Trace (backend rest) former (donorBody.drop 687) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, rotary, ready⟩ := CandidateRotaryGradient.execute (withLiterals rest) s joined coefficients
  have frame := local_mla_fa4_absorb_dx.CandidateBackward.preserveSaved rotary (by decide +kernel) saved
  obtain ⟨t, tail, result⟩ := CandidateGradientTail.execute rest a frame
    ⟨ready.heads, ready.key, ready.query⟩
  exact ⟨t, pin (rotary.concat tail) layout_arithmetic, result⟩

attribute [local irreducible] Kernels.candidate relabel in
private theorem output (rest : Algebra Word) (s : State Word)
    (joined : Joined s) (saved : Saved s) (coefficients : Coefficients s) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 821) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨t, ran, found⟩ := numeric rest (relabel names.symm s) (seed_joined joined) (seed_saved saved)
    (source_memory (names := names) (by decide +kernel) coefficients)
  have binding : ProgramCorrespondence names (donorBody.drop 687) (targetBody.drop 821) := by
    rw [← layout_donor, ← layout_target]
    exact join CandidateLateSource.Rotary.correspondence CandidateLateSource.Tail.correspondence
  have caps : Transfers M former (sourceBounds names limits) (donorBody.drop 687) := by
    rw [← layout_donor]
    exact append (CandidateLateSource.Rotary.bounded M) (CandidateLateSource.Tail.bounded M)
  exact ⟨relabel names t, transfer M _ _ s t binding caps ran, (relabel_mem names t "out" 0).trans found⟩

private theorem head_source :
    local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.take 435 = targetBody.take 435 := rfl

private theorem through_scores :
    targetBody.take 435 ++ slice targetBody 435 125 = targetBody.take 560 := by
  unfold slice
  rw [← List.take_add]

attribute [local irreducible] Kernels.candidate in
private theorem forward (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 560) s t ∧
      CandidateScores.Ready t ∧ ForwardHeadValues.Output t := by
  obtain ⟨t, ran, ready⟩ := CandidateScores.execute (configured rest) s input gradient
  obtain ⟨a, headRun, recompute⟩ := split (pin ran through_scores.symm)
  obtain ⟨b, witnessed, output⟩ := ForwardOutputs.execute (configured rest) s input
  have same : b = a := Option.some.inj ((pin witnessed head_source).ran.symm.trans headRun.ran)
  exact ⟨t, ran, ready, keep recompute (by decide +kernel) (same ▸ output)⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, scored, ready, heads⟩ := forward rest s input gradient
  obtain ⟨b, adjoints, joined, saved, coefficients⟩ := CandidateBackward.execute (configured rest) a ready heads
  obtain ⟨t, finished, word⟩ := output rest b joined saved coefficients
  have through := concatenate_prefix (body := targetBody) (offset := 560) (count := 261) scored adjoints
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 821) through finished, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateExecution
