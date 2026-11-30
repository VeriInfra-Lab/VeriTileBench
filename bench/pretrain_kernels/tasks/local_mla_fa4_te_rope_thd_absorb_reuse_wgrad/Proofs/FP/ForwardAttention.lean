import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.AbsorbedProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.ForwardScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardHeadProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardOutputCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.JoinedNormalizers

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment)
open local_mla_fa4_absorb_reuse_varlen_dx
open local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource (names limits slice)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 22500000

abbrev chunk := slice ForwardLayout.donor 320 300

private abbrev segmentCode (seg : Segment) := slice ForwardLayout.donor (local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.offset seg) 94

private theorem segmentLayout (seg : Segment) :
    local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.chunk seg ++ (ReusedForwardNormalize.maskCode seg ++
      (ForwardValue.chunk seg ++ ReusedForwardNormalize.logCode seg)) = segmentCode seg := by
  cases seg <;> rfl

private theorem keep_log {M : Algebra Word} {s t : State Word} {code : List ComputeStmt} {seg : Segment}
    (ran : Trace M limits code s t) (log : ReusedForwardNormalize.Normalizers seg s)
    (stays : code.all (avoids (names.regions (ScoreNormalization.Log.target seg))) = Bool.true) :
    ReusedForwardNormalize.Normalizers seg t :=
  fun i live => (preserved M _ i code stays s t ran.ran).trans (log i live)

private theorem read_donor (s : State Word) (r : RegionName) (i : Nat) :
    (relabel names.symm s).mem r i = s.mem (names.regions r) i := by
  have observed := relabel_mem names.symm s (names.regions r) i
  simpa only [Renaming.symm, Equiv.symm_apply_apply] using observed

private theorem from_score {seg : Segment} {s : State Word} (cells : local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.Result seg s) :
    ReusedForwardNormalize.RawScores seg s := by
  intro i live
  have region : names.regions (CandidateWideScore.result seg) = local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.target seg := by cases seg <;> rfl
  have h := read_donor s (CandidateWideScore.result seg) i
  rw [region] at h
  exact h.trans (cells i (by cases seg <;> exact live))

private theorem from_weights (seg : Segment) (s : State Word) (words : ReusedForwardNormalize.Weights seg s) :
    ForwardValue.Weights seg s := by
  intro i live
  let r := ScoreNormalization.Narrow.target seg
  have same : names.regions r = ForwardValue.weightsRegion seg := by cases seg <;> rfl
  have h := read_donor s r i
  rw [same] at h
  exact h.symm.trans (words i (by cases seg <;> exact live))

attribute [local irreducible] local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate in
private theorem segment (rest : Algebra Word) (seg : Segment) (s : State Word) (input : local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.Inputs s)
    (lat : ForwardValue.Latent s) :
    ∃ t, Trace (backend (withLog rest)) limits (segmentCode seg) s t ∧
      ForwardValue.Results seg t ∧ ReusedForwardNormalize.Normalizers seg t := by
  let M := withLog rest
  obtain ⟨a, scores, raw⟩ := local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.execute M seg s input
  obtain ⟨b, mask, masked, weights⟩ := ReusedForwardNormalize.mask M seg a (from_score raw)
  obtain ⟨c, value, result⟩ := ForwardValue.execute M seg b (from_weights seg b weights)
    (keep (scores.concat mask) (by cases seg <;> decide +kernel) lat)
  have logits : ReusedForwardNormalize.Masked seg c :=
    fun i live => (preserved _ _ i _ (by cases seg <;> decide +kernel) b c value.ran).trans (masked i live)
  obtain ⟨t, log, normalizers⟩ := ReusedForwardNormalize.logs rest seg c logits
  exact ⟨t, pin (scores.concat (mask.concat (value.concat log))) (segmentLayout seg),
    keep log (by cases seg <;> decide +kernel) result, normalizers⟩

structure Inputs (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  keyHeads : local_mla_fa4_absorb_varlen_dx.AdjointMatrix.HeadKeys.Coefficients s
  normalized : ForwardValue.Latent s
  queryZero : ZeroMemory s "candidate_vcat_4" 65536
  keyZero : ZeroMemory s "candidate_vcat_5" 8192

private theorem keep_absorbed {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (prepared : Inputs s)
    (absorb : AbsorbedProjection.Absorbed t)
    (q : code.all (avoids "candidate_vcat_4") = Bool.true)
    (k : code.all (avoids "candidate_vcat_5") = Bool.true)
    (p : code.all (avoids "candidate_vto_copy_21") = Bool.true) : local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.Inputs t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i active
    obtain ⟨sign, word⟩ := prepared.queryZero i active
    exact ⟨_, (preserved M _ i code q s t ran.ran).trans
      word, ⟨sign, rfl⟩⟩
  · intro i active
    obtain ⟨sign, word⟩ := prepared.keyZero i active
    exact ⟨_, (preserved M _ i code k s t ran.ran).trans
      word, ⟨sign, rfl⟩⟩
  · intro i active
    let word := local_mla_fa4_absorb_fwd.DotWords.absorbed (decide (i % 512 = 0))
    exact ⟨word, absorb i active, rfl⟩
  · intro i live
    exact ⟨_, (preserved M _ i code p s t ran.ran).trans
      (prepared.normalized i live), rfl⟩

private theorem keep_joined {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (log : JoinedNormalizers.Joined s)
    (frame : code.all (avoids (names.regions "candidate_vcat_10")) = Bool.true) :
    JoinedNormalizers.Joined t := by
  intro i live
  have carried := preserved M _ i code frame s t ran.ran
  exact (read_donor t "candidate_vcat_10" i).trans
    (carried.trans ((read_donor s "candidate_vcat_10" i).symm.trans (log i live)))

private theorem layout :
    AbsorbedProjection.chunk ++ (segmentCode .first ++ (segmentCode .middle ++
      (segmentCode .last ++ (ForwardValueJoin.chunk ++ (JoinedNormalizers.chunk ++ ForwardHeadProjection.chunk))))) =
      chunk := rfl

attribute [local irreducible] relabel local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (data : Inputs s) :
    ∃ t, Trace (backend (withLog rest)) limits chunk s t ∧
      JoinedNormalizers.Joined t ∧ ForwardOutputCasts.InputZero t := by
  let M := withLog rest
  obtain ⟨a, absorb, absorbed⟩ := AbsorbedProjection.execute M s data.query data.keyHeads
  have i := keep_absorbed absorb data absorbed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have latent : ForwardValue.Latent a := keep absorb (by decide +kernel) data.normalized
  obtain ⟨b, first, x, lx⟩ := segment rest .first a i latent
  have atB := local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.keep_inputs first i (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have latentB := keep first (by decide +kernel) latent
  obtain ⟨c, middle, y, ly⟩ := segment rest .middle b atB latentB
  have atC := local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardScores.keep_inputs middle atB (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨d, last, z, lz⟩ := segment rest .last c atC (keep middle (by decide +kernel) latentB)
  obtain ⟨e, join, packed⟩ := ForwardValueJoin.execute M d
    (keep (middle.concat last) (by decide +kernel) x) (keep last (by decide +kernel) y) z
  obtain ⟨f, logs, log⟩ := JoinedNormalizers.execute M e
    (keep_log (middle.concat (last.concat join)) lx (by decide +kernel))
    (keep_log (last.concat join) ly (by decide +kernel)) (keep_log join lz (by decide +kernel))
  have valueInput : ForwardValueJoin.Packed f := by
    intro i live
    obtain ⟨seg, row, word⟩ := packed i live
    exact ⟨seg, row, (preserved _ _ i _ (by decide +kernel) e f logs.ran).trans word⟩
  have early := absorb.concat (first.concat (middle.concat (last.concat (join.concat logs))))
  have coefficients : ForwardHeadProjection.Weights f := keep early (by decide +kernel) data.keyHeads
  obtain ⟨t, project, zero⟩ := ForwardHeadProjection.execute M f valueInput coefficients
  have final := pin (absorb.concat (first.concat (middle.concat (last.concat
    (join.concat (logs.concat project)))))) layout
  exact ⟨t, final,
    keep_joined project log (by decide +kernel), zero⟩

#axiomsClean segment
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.ForwardAttention
