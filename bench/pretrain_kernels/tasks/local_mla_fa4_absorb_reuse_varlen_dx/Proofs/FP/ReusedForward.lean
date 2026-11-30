import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedAbsorbedProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardHeadProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardOutputCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.JoinedNormalizers

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment)
open CandidateTraceSource (names targetBody limits slice)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 22500000

abbrev chunk := slice targetBody 320 300

private abbrev segmentCode (seg : Segment) := slice targetBody (ForwardScores.offset seg) 94

private theorem segmentLayout (seg : Segment) :
    ForwardScores.chunk seg ++ (ReusedForwardNormalize.maskCode seg ++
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

private theorem from_score {seg : Segment} {s : State Word} (cells : ForwardScores.Result seg s) :
    ReusedForwardNormalize.RawScores seg s := by
  intro i live
  have region : names.regions (CandidateWideScore.result seg) = ForwardScores.target seg := by cases seg <;> rfl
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

attribute [local irreducible] Kernels.candidate in
private theorem segment (rest : Algebra Word) (seg : Segment) (s : State Word) (input : ForwardScores.Inputs s)
    (lat : ForwardValue.Latent s) :
    ∃ t, Trace (backend (withLog rest)) limits (segmentCode seg) s t ∧
      ForwardValue.Results seg t ∧ ReusedForwardNormalize.Normalizers seg t := by
  let M := withLog rest
  obtain ⟨a, scores, raw⟩ := ForwardScores.execute M seg s input
  obtain ⟨b, mask, masked, weights⟩ := ReusedForwardNormalize.mask M seg a (from_score raw)
  obtain ⟨c, value, result⟩ := ForwardValue.execute M seg b (from_weights seg b weights)
    (keep (scores.concat mask) (by cases seg <;> decide +kernel) lat)
  have logits : ReusedForwardNormalize.Masked seg c :=
    fun i live => (preserved _ _ i _ (by cases seg <;> decide +kernel) b c value.ran).trans (masked i live)
  obtain ⟨t, log, normalizers⟩ := ReusedForwardNormalize.logs rest seg c logits
  exact ⟨t, pin (scores.concat (mask.concat (value.concat log))) (segmentLayout seg),
    keep log (by cases seg <;> decide +kernel) result, normalizers⟩

private theorem keep_absorbed {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (prepared : ReusedCandidatePreparation.Prepared s)
    (absorb : ReusedAbsorbedProjection.Absorbed t)
    (q : code.all (avoids "candidate_vcat_4") = Bool.true)
    (k : code.all (avoids "candidate_vcat_5") = Bool.true)
    (p : code.all (avoids "candidate_vto_copy_21") = Bool.true) : ForwardScores.Inputs t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i active
    obtain ⟨sign, word⟩ := prepared.queryZero i active
    exact ⟨_, (preserved M _ i code q s t ran.ran).trans
      ((read_donor s "candidate_vcat_4" i).symm.trans word), ⟨sign, rfl⟩⟩
  · intro i active
    obtain ⟨sign, word⟩ := prepared.keyZero i active
    exact ⟨_, (preserved M _ i code k s t ran.ran).trans
      ((read_donor s "candidate_vcat_5" i).symm.trans word), ⟨sign, rfl⟩⟩
  · intro i active
    let word := local_mla_fa4_absorb_fwd.DotWords.absorbed (decide (i % 512 = 0))
    exact ⟨word, absorb i active, rfl⟩
  · intro i live
    exact ⟨_, (preserved M _ i code p s t ran.ran).trans
      ((read_donor s "candidate_vto_copy_21" i).symm.trans
        (prepared.projections.normalized i live)), rfl⟩

def savedRegions : List RegionName :=
  (["candidate_vmm_1", "candidate_vmm_2", "candidate_vto_copy_21", "candidate_vto_copy_5",
    "candidate_vto_copy_6", "candidate_vto_copy_14", "candidate_vto_copy_15",
    "candidate_vcat_4", "candidate_vcat_5"] : List RegionName) ++ FullCandidateStem.savedRegions

theorem keep_prepared {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (data : ReusedCandidatePreparation.Prepared s)
    (untouched : savedRegions.all (fun r => code.all (avoids (names.regions r))) = Bool.true) :
    ReusedCandidatePreparation.Prepared t := by
  have same {r : RegionName} (rIn : r ∈ savedRegions) (i : Nat) :
      (relabel names.symm t).mem r i = (relabel names.symm s).mem r i :=
    preserved M _ i code (List.all_eq_true.mp untouched r rIn) s t ran.ran
  have carried {r : RegionName} {n : Nat} {v : Nat → Cell Word}
      (rIn : r ∈ savedRegions) (data : MemoryAs (relabel names.symm s) r n v) :
      MemoryAs (relabel names.symm t) r n v :=
    fun i live => (same rIn i).trans (data i live)
  have finite {r : RegionName} {n : Nat} (rIn : r ∈ savedRegions)
      (data : FiniteAngleCast.FiniteMemory (relabel names.symm s) r n) :
      FiniteAngleCast.FiniteMemory (relabel names.symm t) r n := by
    intro i live
    obtain ⟨word, observed, h⟩ := data i live
    exact ⟨word, (same rIn i).trans observed, h⟩
  have zero {r : RegionName} {n : Nat} (rIn : r ∈ savedRegions)
      (data : local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords.ZeroMemory (relabel names.symm s) r n) :
      local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords.ZeroMemory (relabel names.symm t) r n := by
    intro i live
    obtain ⟨sign, cell⟩ := data i live
    exact ⟨sign, (same rIn i).trans cell⟩
  let p := data.projections
  let v := p.saved
  exact ⟨⟨carried (by decide) p.query, carried (by decide) p.latent, carried (by decide) p.normalized,
    carried (by decide) p.keyHeads, carried (by decide) p.outputWeight, finite (by decide) p.cosine,
    finite (by decide) p.sine, ⟨carried (by decide) v.queryInput, carried (by decide) v.queryNorm,
      carried (by decide) v.keyInput, carried (by decide) v.keyNorm, carried (by decide) v.queryGain,
      carried (by decide) v.keyGain, carried (by decide) v.queryWeight, carried (by decide) v.queryHeads,
      carried (by decide) v.keyWeight⟩⟩, zero (by decide) data.queryZero, zero (by decide) data.keyZero⟩

private theorem keep_joined {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (log : JoinedNormalizers.Joined s)
    (frame : code.all (avoids (names.regions "candidate_vcat_10")) = Bool.true) :
    JoinedNormalizers.Joined t := by
  intro i live
  have carried := preserved M _ i code frame s t ran.ran
  exact (read_donor t "candidate_vcat_10" i).trans
    (carried.trans ((read_donor s "candidate_vcat_10" i).symm.trans (log i live)))

private theorem layout :
    ReusedAbsorbedProjection.chunk ++ (segmentCode .first ++ (segmentCode .middle ++
      (segmentCode .last ++ (ForwardValueJoin.chunk ++ (JoinedNormalizers.chunk ++ ForwardHeadProjection.chunk))))) =
      chunk := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (data : ReusedCandidatePreparation.Prepared s) :
    ∃ t, Trace (backend (withLog rest)) limits chunk s t ∧ ReusedCandidatePreparation.Prepared t ∧
      JoinedNormalizers.Joined t ∧ ForwardOutputCasts.InputZero t := by
  let M := withLog rest
  obtain ⟨a, absorb, absorbed⟩ := ReusedAbsorbedProjection.execute M s data
  have i := keep_absorbed absorb data absorbed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have normal : ForwardValue.Latent s :=
    fun i live => (read_donor s "candidate_vto_copy_21" i).symm.trans
      (data.projections.normalized i live)
  have latent : ForwardValue.Latent a := keep absorb (by decide +kernel) normal
  obtain ⟨b, first, x, lx⟩ := segment rest .first a i latent
  have atB := ForwardScores.keep_inputs first i (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have latentB := keep first (by decide +kernel) latent
  obtain ⟨c, middle, y, ly⟩ := segment rest .middle b atB latentB
  have atC := ForwardScores.keep_inputs middle atB (by decide +kernel) (by decide +kernel)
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
  have keys : ForwardHeadProjection.Weights s :=
    fun i live => (read_donor s "candidate_vto_copy_5" i).symm.trans
      (data.projections.keyHeads i live)
  have coefficients : ForwardHeadProjection.Weights f := keep early (by decide +kernel) keys
  obtain ⟨t, project, zero⟩ := ForwardHeadProjection.execute M f valueInput coefficients
  have final := pin (absorb.concat (first.concat (middle.concat (last.concat
    (join.concat (logs.concat project)))))) layout
  exact ⟨t, final, keep_prepared final data (by decide +kernel),
    keep_joined project log (by decide +kernel), zero⟩

#axiomsClean segment
#axiomsClean keep_prepared
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedForward
