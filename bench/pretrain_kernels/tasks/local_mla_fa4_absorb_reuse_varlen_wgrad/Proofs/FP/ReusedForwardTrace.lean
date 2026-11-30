import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedPreparedSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedPreparedSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedPreparedSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedPreparedSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedForwardSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedForwardSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedForwardSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedForwardSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedForwardSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedCandidateSetup

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedForwardTrace

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_reuse_varlen_dx
open local_mla_fa4_absorb_varlen_wgrad

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 19700000

abbrev names := ReusedForwardSource.names
abbrev front := ReusedPreparedSource.names
abbrev dx := local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource.names
abbrev prepared := local_mla_fa4_absorb_varlen_wgrad.CandidateForwardSource.names
abbrev body := Kernels.candidate.surfaceBody
abbrev limits := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private abbrev dxView (s : State Word) := relabel dx.symm (relabel names.symm (relabel front s))

private theorem prepared_view {s : State Word}
    (h : local_mla_fa4_absorb_varlen_dx.FullCandidateStem.Projected (relabel prepared.symm s))
    (query : ZeroMemory s "candidate_vcat_4" 65536)
    (key : ZeroMemory s "candidate_vcat_5" 8192) :
    ReusedCandidatePreparation.Prepared (relabel names.symm (relabel front s)) := by
  have cell {r : RegionName} {n : Nat} {v : Nat → Cell Word}
      (same : front.symm.regions (names.regions (dx.regions r)) = prepared.regions r)
      (w : MemoryAs (relabel prepared.symm s) r n v) : MemoryAs (dxView s) r n v := by
    intro i live
    change s.mem (front.symm.regions (names.regions (dx.regions r))) i = _
    rw [same]
    exact w i live
  have finite {r : RegionName} {n : Nat}
      (same : front.symm.regions (names.regions (dx.regions r)) = prepared.regions r)
      (w : FiniteMemory (relabel prepared.symm s) r n) : FiniteMemory (dxView s) r n := by
    intro i live
    obtain ⟨v, word, finite⟩ := w i live
    refine ⟨v, ?_, finite⟩
    change s.mem (front.symm.regions (names.regions (dx.regions r))) i = _
    rw [same]
    exact word
  have zero {r : RegionName} {n : Nat}
      (same : front.symm.regions (names.regions (dx.regions r)) = r)
      (w : ZeroMemory s r n) : ZeroMemory (dxView s) r n := by
    intro i live
    obtain ⟨negative, word⟩ := w i live
    refine ⟨negative, ?_⟩
    change s.mem (front.symm.regions (names.regions (dx.regions r))) i = _
    rw [same]
    exact word
  let v := h.saved
  refine ⟨⟨cell ?_ h.query, cell ?_ h.latent, cell ?_ h.normalized,
    cell ?_ h.keyHeads, cell ?_ h.outputWeight, finite ?_ h.cosine, finite ?_ h.sine,
    ⟨cell ?_ v.queryInput, cell ?_ v.queryNorm, cell ?_ v.keyInput, cell ?_ v.keyNorm,
      cell ?_ v.queryGain, cell ?_ v.keyGain, cell ?_ v.queryWeight, cell ?_ v.queryHeads, cell ?_ v.keyWeight⟩⟩,
    zero ?_ query, zero ?_ key⟩
  all_goals decide +kernel

private theorem input_view {s : State Word} (h : Inputs s) : Inputs (relabel front.symm s) :=
  ⟨source_memory rfl h.wq, source_memory rfl h.gq, source_memory rfl h.projQ,
    source_memory rfl h.wk, source_memory rfl h.gk, source_memory rfl h.projK,
    source_memory rfl h.wo, source_memory rfl h.tokens⟩

private theorem front_donor_layout :
    ReusedPreparedSource.slice ReusedPreparedSource.donor 0 80 ++
      (ReusedPreparedSource.slice ReusedPreparedSource.donor 80 80 ++
      (ReusedPreparedSource.slice ReusedPreparedSource.donor 160 80 ++ ReusedPreparedSource.slice ReusedPreparedSource.donor 240 80)) =
      ReusedPreparedSource.donor.take 320 := rfl

private theorem front_target_layout :
    chunk 0 80 ++ (chunk 80 80 ++ (chunk 160 80 ++ chunk 240 80)) = body.take 320 := rfl

private theorem forward_donor_layout :
    ReusedForwardSource.slice ReusedForwardSource.donor 320 75 ++
      (ReusedForwardSource.slice ReusedForwardSource.donor 395 75 ++
        (ReusedForwardSource.slice ReusedForwardSource.donor 470 75 ++ ReusedForwardSource.slice ReusedForwardSource.donor 545 75)) =
      ReusedForward.chunk := rfl

private theorem forward_target_layout :
    chunk 320 75 ++ (chunk 395 75 ++ (chunk 470 75 ++ (chunk 545 75 ++ chunk 620 26))) = chunk 320 326 := rfl

structure Ready (s : State Word) : Prop where
  setup : ReusedCandidateSetup.Ready (relabel names.symm s)
  logs : JoinedNormalizers.Joined (relabel names.symm s)
  outputs : ForwardOutputCasts.InputZero (relabel names.symm s)

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (divisor : (backend (withLog rest)).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend (withLog rest)) limits (body.take 646) s t ∧ Ready t ∧
      local_mla_fa4_absorb_varlen_wgrad.CandidateForward.Coefficients t := by
  let m := withLog rest
  let M := backend m
  obtain ⟨t, stemRun, packed, q, k⟩ := CandidatePrepared.execute m (relabel front.symm s) (input_view inputs) divisor
  obtain ⟨a, part1, others⟩ := split (pin stemRun front_donor_layout.symm)
  obtain ⟨b, part2, others⟩ := split others
  obtain ⟨c, part3, part4⟩ := split others
  let u := relabel front t
  let seed := relabel names.symm u
  have first := ReusedPreparedSource.Part1.execute M s a part1
  have second := ReusedPreparedSource.Part2.execute M (relabel front a) b ((relabel_inverse front.symm a).symm ▸ part2)
  have third := ReusedPreparedSource.Part3.execute M (relabel front b) c ((relabel_inverse front.symm b).symm ▸ part3)
  have fourth := ReusedPreparedSource.Part4.execute M (relabel front c) t ((relabel_inverse front.symm c).symm ▸ part4)
  have prefixRan := pin (first.concat (second.concat (third.concat fourth))) front_target_layout
  obtain ⟨v, forward, post, logs, outputs⟩ := ReusedForward.execute rest seed (prepared_view packed q k)
  obtain ⟨d, score1, more⟩ := split (pin forward forward_donor_layout.symm)
  obtain ⟨e, score2, more⟩ := split more
  obtain ⟨f, score3, score4⟩ := split more
  have stage1 := ReusedForwardSource.Part1.execute M u d score1
  have stage2 := ReusedForwardSource.Part2.execute M (relabel names d) e ((relabel_inverse names.symm d).symm ▸ score2)
  have stage3 := ReusedForwardSource.Part3.execute M (relabel names e) f ((relabel_inverse names.symm e).symm ▸ score3)
  have stage4 := ReusedForwardSource.Part4.execute M (relabel names f) v ((relabel_inverse names.symm f).symm ▸ score4)
  have through := prefixRan.concat (stage1.concat (stage2.concat (stage3.concat stage4)))
  obtain ⟨w, setup, ready⟩ := ReusedCandidateSetup.execute m v post
    (relabel_inverse names.symm v ▸
      source_memory (names := names) (source := "input1") rfl (keep through (by decide +kernel) gradient))
  have actual := ReusedForwardSource.Part5.execute M (relabel names v) w ((relabel_inverse names.symm v).symm ▸ setup)
  have source := ReusedForward.keep_prepared setup post (by decide +kernel)
  have readyOut : Ready (relabel names w) := by
    constructor
    · exact (relabel_inverse names.symm w).symm ▸ ready
    · exact (relabel_inverse names.symm w).symm ▸ ReusedBackward.carry setup (by decide +kernel) logs
    · exact (relabel_inverse names.symm w).symm ▸ keep setup (by decide +kernel) outputs
  have native : MemoryAs w "candidate_vto_copy_21" 65536
      (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent) :=
    relabel_inverse dx w ▸ (target_memory (names := dx) rfl source.projections.normalized)
  have coeff : local_mla_fa4_absorb_varlen_wgrad.CandidateForward.Coefficients (relabel names w) :=
    target_memory (names := names) (by decide +kernel) native
  have run := pin (stage1.concat (stage2.concat (stage3.concat (stage4.concat actual)))) forward_target_layout
  exact ⟨relabel names w, concatenate_prefix (body := body) (offset := 320) (count := 326) prefixRan run,
    readyOut, coeff⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedForwardTrace
