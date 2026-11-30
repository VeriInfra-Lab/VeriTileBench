import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateRaw
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateFinishSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateFinishSource.Normalizers
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateFinishSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSavedSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateExecution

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
open CandidateFinishSource (slice donorBody targetBody former limits names)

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
  ⟨source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.queryInput),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.queryNorm),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.keyInput),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.keyNorm),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.queryGain),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.keyGain),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.queryWeight),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.queryHeads),
    source_memory (names := names) (by decide +kernel) (target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl data.keyWeight)⟩

private theorem donor_layout :
    slice donorBody 687 124 ++ (slice donorBody 811 100 ++ slice donorBody 911 80) = donorBody.drop 687 := rfl

private theorem target_layout :
    slice targetBody 779 124 ++ (slice targetBody 903 100 ++ slice targetBody 1003 80) = targetBody.drop 779 := rfl

attribute [local irreducible] relabel Kernels.candidate in
private theorem output (rest : Algebra Word) (s : State Word)
    (gradient : CandidateBackward.Joined s) (saved : CandidateSaved.fields s) (weights : HeadWeights s) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 779) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend rest
  obtain ⟨t, ran, word⟩ := local_mla_fa4_absorb_lseonly_dx.CandidateExecution.numeric rest (relabel names.symm s)
    ⟨source_memory (names := names) rfl gradient.query,
      source_memory (names := names) rfl gradient.key, source_memory (names := names) rfl gradient.value⟩
    (saved_at_source saved) (source_memory (names := names) (by decide +kernel) weights)
  have binding : ProgramCorrespondence names (donorBody.drop 687) (targetBody.drop 779) := by
    rw [← donor_layout, ← target_layout]
    exact CandidateFinishSource.join CandidateFinishSource.Rotary.correspondence
      (CandidateFinishSource.join CandidateFinishSource.Normalizers.correspondence CandidateFinishSource.Output.correspondence)
  have caps : Transfers M former (sourceBounds names limits) (donorBody.drop 687) := by
    rw [← donor_layout]
    exact append (CandidateFinishSource.Rotary.bounded M)
      (append (CandidateFinishSource.Normalizers.bounded M) (CandidateFinishSource.Output.bounded M))
  exact ⟨relabel names t, CandidateFinishSource.transfer M _ _ s t binding caps ran,
    (relabel_mem names t "out" 0).trans word⟩

private theorem preserve_saved {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (ran : Trace M limits code s t) (data : CandidateSaved.fields s)
    (frame : (["candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20",
      "candidate_vrsqrt_1", "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy",
      "candidate_vto_copy_2", "candidate_vto_copy_3"] : List RegionName).all
        (fun r => code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r)) = Bool.true) :
    CandidateSaved.fields t := by
  have preserve {r : RegionName} {count : Nat} {word : Nat → Cell Word}
      (seen : local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names.regions r ∈
        (["candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20",
          "candidate_vrsqrt_1", "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy",
          "candidate_vto_copy_2", "candidate_vto_copy_3"] : List RegionName))
      (cells : MemoryAs (relabel local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names.symm s) r count word) :
      MemoryAs (relabel local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names.symm t) r count word :=
    source_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl
      (keep ran (List.all_eq_true.mp frame _ seen)
        (relabel_inverse local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names s ▸ target_memory (names := local_mla_fa4_absorb_sink_dx.CandidateSavedSource.names) rfl cells))
  exact ⟨preserve (by decide +kernel) data.queryInput, preserve (by decide +kernel) data.queryNorm,
    preserve (by decide +kernel) data.keyInput, preserve (by decide +kernel) data.keyNorm,
    preserve (by decide +kernel) data.queryGain, preserve (by decide +kernel) data.keyGain,
    preserve (by decide +kernel) data.queryWeight, preserve (by decide +kernel) data.queryHeads,
    preserve (by decide +kernel) data.keyWeight⟩

private theorem projection_prefix :
    targetBody.take 155 ++ slice targetBody 155 337 = targetBody.take 492 := by
  unfold slice
  rw [← List.take_add]

private theorem saved_prefix :
    targetBody.take 181 ++ slice targetBody 181 311 = targetBody.take 492 := by
  unfold slice
  rw [← List.take_add]

private abbrev prefixNames := CandidatePrefixSource.names
private abbrev projectionNames := CandidateProjectionSource.names

private theorem transfer_ready {s : State Word} {before after : RegionName}
    {width : Nat} {value : Nat → Cell Word}
    (same : prefixNames.regions before = projectionNames.regions after)
    (observed : MemoryAs (relabel prefixNames.symm s) before width value) :
    MemoryAs (relabel projectionNames.symm s) after width value := by
  have lifted : MemoryAs s (projectionNames.regions after) width value :=
    relabel_inverse prefixNames s ▸ target_memory (names := prefixNames) same observed
  exact source_memory (names := projectionNames) rfl lifted

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : CandidateProjections.Previous s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let cfg := configured rest
  obtain ⟨a, attention, heads, lse, data⟩ := CandidateAttention.execute cfg s inputs sink
  obtain ⟨p, projected, afterProjection⟩ := split (pin attention projection_prefix.symm)
  have raw := CandidateRaw.read cfg s p inputs projected
  have setup : CandidateProjections.DonorSetup (relabel projectionNames.symm a) :=
    ⟨source_memory (names := projectionNames) (by decide +kernel) (keep afterProjection (by decide +kernel) raw.1),
      transfer_ready (by decide +kernel) data.query,
      transfer_ready (by decide +kernel) data.latent,
      source_memory (names := projectionNames) (by decide +kernel) (keep afterProjection (by decide +kernel) raw.2),
      transfer_ready (by decide +kernel) data.key,
      transfer_ready (by decide +kernel) data.keyHeads,
      transfer_ready (by decide +kernel) data.outputWeights⟩
  obtain ⟨b, projection, ready⟩ := CandidateProjections.execute cfg a setup
    (keep attention (by decide +kernel) gradient)
  obtain ⟨c, backward, gradients⟩ := CandidateBackward.execute cfg b ready
    (keep projection (by decide +kernel) heads) (keep projection (by decide +kernel) lse)
  obtain ⟨savedAt, savedRun, other⟩ := split (pin attention saved_prefix.symm)
  have saved := CandidateSaved.read cfg s savedAt inputs savedRun
  have afterSave := other.concat (projection.concat backward)
  obtain ⟨t, final, value⟩ := output rest c gradients
    (preserve_saved afterSave saved.1 (by decide +kernel))
    (keep afterSave (by decide +kernel) saved.2)
  have throughProjection := concatenate_prefix (body := targetBody) (offset := 492) (count := 26) attention projection
  have complete := concatenate_prefix (body := targetBody) (offset := 518) (count := 261) throughProjection backward
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 779) complete final, value⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateExecution
