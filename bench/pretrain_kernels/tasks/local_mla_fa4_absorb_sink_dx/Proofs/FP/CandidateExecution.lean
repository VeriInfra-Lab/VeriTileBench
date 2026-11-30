import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateTailSource.Finish
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateTailSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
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

private theorem saved_at_source {s : State Word} (data : CandidateSaved.fields s) : Saved (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.queryInput),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.queryNorm),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.keyInput),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.keyNorm),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.queryGain),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.keyGain),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.queryWeight),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.queryHeads),
    source_memory (names := names) (by decide +kernel) (target_memory (names := CandidateSavedSource.names) rfl data.keyWeight)⟩

private theorem donor_layout :
    slice donorBody 687 124 ++ slice donorBody 811 180 = donorBody.drop 687 := rfl

private theorem target_layout :
    slice targetBody 717 124 ++ slice targetBody 841 180 = targetBody.drop 717 := rfl

attribute [local irreducible] relabel Kernels.candidate in
private theorem output (rest : Algebra Word) (s : State Word)
    (gradient : CandidateBackward.Joined s) (saved : CandidateSaved.fields s) (weights : HeadWeights s) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 717) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨t, ran, word⟩ := local_mla_fa4_absorb_lseonly_dx.CandidateExecution.numeric rest (relabel names.symm s)
    ⟨source_memory (names := names) rfl gradient.query,
      source_memory (names := names) rfl gradient.key, source_memory (names := names) rfl gradient.value⟩
    (saved_at_source saved) (source_memory (names := names) (by decide +kernel) weights)
  have binding : ProgramCorrespondence names (donorBody.drop 687) (targetBody.drop 717) := by
    rw [← donor_layout, ← target_layout]
    exact CandidateTailSource.join CandidateTailSource.Rotary.correspondence CandidateTailSource.Finish.correspondence
  have caps : Transfers M former (sourceBounds names limits) (donorBody.drop 687) := by
    rw [← donor_layout]
    exact append (CandidateTailSource.Rotary.bounded M) (CandidateTailSource.Finish.bounded M)
  exact ⟨relabel names t, CandidateTailSource.transfer M _ _ s t binding caps ran,
    (relabel_mem names t "out" 0).trans word⟩

private theorem preserve_saved {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (ran : Trace M limits code s t) (data : CandidateSaved.fields s)
    (frame : (["candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20",
      "candidate_vrsqrt_1", "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy",
      "candidate_vto_copy_2", "candidate_vto_copy_3"] : List RegionName).all
        (fun r => code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r)) = Bool.true) :
    CandidateSaved.fields t := by
  have preserve {r : RegionName} {count : Nat} {word : Nat → Cell Word}
      (seen : CandidateSavedSource.names.regions r ∈
        (["candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20",
          "candidate_vrsqrt_1", "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy",
          "candidate_vto_copy_2", "candidate_vto_copy_3"] : List RegionName))
      (cells : MemoryAs (relabel CandidateSavedSource.names.symm s) r count word) :
      MemoryAs (relabel CandidateSavedSource.names.symm t) r count word :=
    source_memory (names := CandidateSavedSource.names) rfl
      (keep ran (List.all_eq_true.mp frame _ seen)
        (relabel_inverse CandidateSavedSource.names s ▸ target_memory (names := CandidateSavedSource.names) rfl cells))
  exact ⟨preserve (by decide +kernel) data.queryInput, preserve (by decide +kernel) data.queryNorm,
    preserve (by decide +kernel) data.keyInput, preserve (by decide +kernel) data.keyNorm,
    preserve (by decide +kernel) data.queryGain, preserve (by decide +kernel) data.keyGain,
    preserve (by decide +kernel) data.queryWeight, preserve (by decide +kernel) data.queryHeads,
    preserve (by decide +kernel) data.keyWeight⟩

private theorem prefix_layout :
    targetBody.take 181 ++ slice targetBody 181 275 = targetBody.take 456 := by
  unfold slice
  rw [← List.take_add]

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : local_mla_fa4_absorb_dx.CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := configured rest
  obtain ⟨a, first, incoming⟩ := CandidateForward.execute cfg s inputs sink gradient
  obtain ⟨prefixState, prefixRun, restOfForward⟩ := split (pin first prefix_layout.symm)
  have saved := CandidateSaved.read cfg s prefixState inputs prefixRun
  obtain ⟨d, backward, words⟩ := CandidateBackward.execute cfg a incoming
  obtain ⟨t, finished, word⟩ := output rest d words (preserve_saved (restOfForward.concat backward) saved.1 (by decide +kernel))
    (keep (restOfForward.concat backward) (by decide +kernel) saved.2)
  have throughBackward := concatenate_prefix (body := targetBody) (offset := 456) (count := 261) first backward
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 717) throughBackward finished, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateExecution
