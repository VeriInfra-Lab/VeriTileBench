import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateInputTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateProjectionSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateRotationSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (backend primitive)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep zero_keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15500000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds

private theorem atProjection {s : State Word} (r : CandidateInputTrace.Ready s) :
    Prepared "candidate_" (relabel CandidateProjectionSource.names.symm s) :=
  ⟨source_memory rfl r.tokens, source_memory rfl r.queryWeight, source_memory rfl r.queryGain,
    source_memory rfl r.queryHeads, source_memory rfl r.keyWeight, source_memory rfl r.keyGain,
    source_memory rfl r.keyHeads, source_memory rfl r.outputWeight⟩

theorem finite_move {p : Renaming} {s : State Word} {r dest : RegionName} {n : Nat}
    (named : p.regions r = dest) (h : FiniteMemory s r n) :
    FiniteMemory (relabel p s) dest n := by
  intro i live
  obtain ⟨v, cell, finite⟩ := h i live
  refine ⟨v, ?_, finite⟩
  rw [← named]
  exact (relabel_mem p s r i).trans cell

theorem zero_move {p : Renaming} {s : State Word} {r dest : RegionName} {n : Nat}
    (named : p.regions r = dest) (h : ZeroMemory s r n) :
    ZeroMemory (relabel p s) dest n := by
  intro i live
  obtain ⟨sign, cell⟩ := h i live
  refine ⟨sign, ?_⟩
  rw [← named]
  exact (relabel_mem p s r i).trans cell

private theorem projectionLayout :
    ProjectionCorrespondence.candidate Bool.false =
      CandidateProjectionSource.slice CandidateProjectionSource.donor 80 106 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits (body.take 320) s t ∧
      FullCandidateStem.Projected (relabel CandidateForwardSource.names.symm t) ∧
      ZeroMemory t "candidate_vcat_4" 65536 ∧ ZeroMemory t "candidate_vcat_5" 8192 := by
  let M := backend rest
  let pn := CandidateProjectionSource.names
  let rn := CandidateRotationSource.names
  let fn := CandidateForwardSource.names
  obtain ⟨a, setup, ready⟩ := CandidateInputTrace.execute rest s input
  let source := relabel pn.symm a
  obtain ⟨b, projected, w⟩ := ProjectedRun.candidate (primitive rest) Bool.false source divisor (atProjection ready)
  have saved := CandidateNormalizationReadback.execute (primitive rest) source b divisor (atProjection ready)
    projected w.latent
  let c := relabel pn b
  have project := CandidateProjectionSource.Slice.execute M a b (TraceSources.pin projected projectionLayout)
  have cosC := finite_keep project (by decide +kernel) ready.cosine
  have sinC := finite_keep project (by decide +kernel) ready.sine
  obtain ⟨d, rotation, q, k⟩ := FullCandidateRotation.execute rest (relabel rn.symm c)
    (source_memory (names := rn) rfl (target_memory (names := pn) rfl w.query))
    (source_memory (names := rn) rfl (target_memory (names := pn) rfl w.latent))
    (finite_move (p := rn.symm) rfl cosC) (finite_move (p := rn.symm) rfl sinC)
  let t := relabel rn d
  have rotate := CandidateRotationSource.Slice.execute M c d rotation
  have before := concatenate_prefix (body := body) (offset := 144) (count := 106) setup project
  have query := keep rotate (by decide +kernel) (target_memory (names := pn) rfl w.query)
  have latent := keep rotate (by decide +kernel) (target_memory (names := pn) rfl w.latent)
  have retained {old current next : RegionName} {n : Nat} {v : Nat → Cell Word}
      (mapped : pn.regions old = current) (dest : fn.regions next = current)
      (frame : (CandidateRotationSource.slice CandidateRotationSource.target 250 70).all
        (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids current) = Bool.true)
      (words : VeriTile.Triton.FP.NonAbsorbWideScore.MemoryAs b old n v) :
      VeriTile.Triton.FP.NonAbsorbWideScore.MemoryAs (relabel fn.symm t) next n v :=
    source_memory (names := fn) dest (keep rotate frame (target_memory (names := pn) mapped words))
  refine ⟨t, concatenate_prefix (body := body) (offset := 250) (count := 70) before rotate, ⟨
    source_memory (names := fn) rfl query, source_memory (names := fn) rfl latent, ?_, ?_, ?_,
    finite_move (p := fn.symm) rfl (finite_keep rotate (by decide +kernel) cosC),
    finite_move (p := fn.symm) rfl (finite_keep rotate (by decide +kernel) sinC),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, zero_move (p := rn) rfl q, zero_move (p := rn) rfl k⟩
  · exact retained (current := "candidate_vto_copy_22") (by decide +kernel) (by decide +kernel) (by decide +kernel) w.normalized
  · exact retained (current := "candidate_vto_copy_18") (by decide +kernel) (by decide +kernel) (by decide +kernel) w.keyHeads
  · exact retained rfl rfl (by decide +kernel) w.outputWeight
  · exact retained (current := "candidate_vto_copy_19") (by decide +kernel) (by decide +kernel) (by decide +kernel) saved.queryInput
  · exact retained rfl rfl (by decide +kernel) saved.queryNorm
  · exact retained (current := "candidate_vto_copy_21") (by decide +kernel) (by decide +kernel) (by decide +kernel) saved.keyInput
  · exact retained rfl rfl (by decide +kernel) saved.keyNorm
  · exact retained rfl rfl (by decide +kernel) (keep projected (by decide +kernel) (atProjection ready).queryGain)
  · exact retained rfl rfl (by decide +kernel) (keep projected (by decide +kernel) (atProjection ready).keyGain)
  · exact retained rfl rfl (by decide +kernel) (keep projected (by decide +kernel) (atProjection ready).queryWeight)
  · exact retained rfl rfl (by decide +kernel) (keep projected (by decide +kernel) (atProjection ready).queryHeads)
  · exact retained rfl rfl (by decide +kernel) (keep projected (by decide +kernel) (atProjection ready).keyWeight)

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared
