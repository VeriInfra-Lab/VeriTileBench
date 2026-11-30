import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedBackwardSegment
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReusedCandidateSetup
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientJoin

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.BackwardNumbers

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment)
open local_mla_fa4_absorb_varlen_dx.CandidateScorePack (ScoreWords)
open local_mla_fa4_absorb_reuse_varlen_dx
open local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource (names targetBody slice limits)

noncomputable section
set_option maxRecDepth 37000
set_option maxHeartbeats 24000000

abbrev chunk := slice targetBody 646 384

abbrev Joined (s : State Word) := CandidateGradientJoin.Joined (relabel names.symm s)

theorem carry {A : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace A limits c s t) (frame : c.all (avoids (names.regions r)) = Bool.true)
    (data : MemoryAs (relabel names.symm s) r n v) :
    MemoryAs (relabel names.symm t) r n v :=
  fun i live => (preserved A (names.regions r) i c frame s t ran.ran).trans (data i live)

private theorem keep_scores {A : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {r : RegionName} {q : Bool} (ran : Trace A limits c s t)
    (frame : c.all (avoids (names.regions r)) = Bool.true)
    (data : ScoreWords (relabel names.symm s) r q) :
    ScoreWords (relabel names.symm t) r q := by
  intro i live
  obtain ⟨word, observed, lane⟩ := data i live
  exact ⟨word, (preserved A _ i c frame s t ran.ran).trans observed, lane⟩

private theorem keep_inputs {A : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    (ran : Trace A limits c s t) (ready : ReusedBackwardSegment.Inputs s)
    (q : c.all (avoids (names.regions "candidate_vcat_7")) = Bool.true)
    (k : c.all (avoids (names.regions "candidate_vcat_8")) = Bool.true)
    (v : c.all (avoids (names.regions "candidate_vbmm_6")) = Bool.true)
    (u : c.all (avoids (names.regions "candidate_vmm_10")) = Bool.true) :
    ReusedBackwardSegment.Inputs t :=
  ⟨keep_scores ran q ready.query, keep_scores ran k ready.key, carry ran v ready.value, carry ran u ready.upstream⟩

private theorem keep_result {A : Algebra Word} {c : List ComputeStmt} {s t : State Word} {seg : Segment}
    (ran : Trace A limits c s t) (data : ReusedBackwardSegment.Result seg s)
    (q : c.all (avoids (names.regions (GradientPoint.NarrowQuery.target seg))) = Bool.true)
    (k : c.all (avoids (names.regions (GradientPoint.NarrowKey.target seg))) = Bool.true)
    (v : c.all (avoids (names.regions (GradientPoint.NarrowValue.target seg))) = Bool.true) :
    ReusedBackwardSegment.Result seg t := ⟨carry ran q data.query, carry ran k data.key, carry ran v data.value⟩

private theorem layout :
    ReusedBackwardSegment.chunk .first ++ (ReusedBackwardSegment.chunk .middle ++
      (ReusedBackwardSegment.chunk .last ++ slice targetBody 1015 15)) = chunk := rfl

attribute [local irreducible] relabel local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReusedBackwardSegment.Inputs s)
    (logs : JoinedNormalizers.Joined s) (outputs : ForwardOutputCasts.InputZero s) :
    ∃ t, Trace (backend rest) limits chunk s t ∧ Joined t := by
  obtain ⟨a, first, x⟩ := ReusedBackwardSegment.execute rest .first s input logs outputs
  have atA := keep_inputs first input (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, middle, y⟩ := ReusedBackwardSegment.execute rest .middle a atA
    (carry first (by decide +kernel) logs) (keep first (by decide +kernel) outputs)
  have atB := keep_inputs middle atA (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, last, z⟩ := ReusedBackwardSegment.execute rest .last b atB
    (carry (first.concat middle) (by decide +kernel) logs) (keep (first.concat middle) (by decide +kernel) outputs)
  obtain ⟨t, packed, out⟩ := CandidateGradientJoin.execute rest (relabel names.symm c)
    (keep_result (middle.concat last) x (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (keep_result last y (by decide +kernel) (by decide +kernel) (by decide +kernel)) z
  have join := CandidateTraceSource.Join.transport (backend rest) c t packed
  refine ⟨relabel names t, pin (first.concat (middle.concat (last.concat join))) layout, ?_⟩
  have inverse : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  change CandidateGradientJoin.Joined (relabel names.symm (relabel names t))
  rw [inverse]
  exact out

#axiomsClean carry
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.BackwardNumbers
