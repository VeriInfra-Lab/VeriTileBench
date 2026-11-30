import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateGradientJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateHeadGradientWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateGradientPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateBackwardSource (targetBody slice limits)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 6700000

theorem keep {M : Algebra Word} {body : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace M limits body s t) (frame : body.all (avoids r) = Bool.true) (known : MemoryAs s r n v) :
    MemoryAs t r n v :=
  fun i fit => (preserved M r i _ frame s t ran.ran).trans (known i fit)

private theorem joined_layout :
    slice targetBody 426 123 ++ (slice targetBody 549 123 ++ slice targetBody 672 15) =
      slice targetBody 426 261 := rfl

private theorem layout :
    slice targetBody 256 170 ++ slice targetBody 426 261 = slice targetBody 256 431 := rfl

private theorem frame {body : List ComputeStmt} {ports : List RegionName}
    (checked : ports.all (fun r => body.all (avoids r)) = Bool.true)
    {r : RegionName} (member : r ∈ ports) : body.all (avoids r) = Bool.true :=
  List.all_eq_true.mp checked r member

private theorem after_first :
    (["candidate_vcat_3", "candidate_vcat_4", "candidate_vbmm_5", "candidate_vmm_8", "candidate_vcat_5",
      "candidate_vcat_6"] : List RegionName).all
        (fun r => (slice targetBody 426 123).all (avoids r)) = Bool.true := by decide +kernel

private theorem preserve_forward {M : Algebra Word} {s t : State Word}
    (ran : Trace M limits (slice targetBody 426 123) s t) (before : CandidateForward.Ready s) :
    CandidateForward.Ready t :=
  ⟨keep ran (frame after_first (by decide)) before.query,
    keep ran (frame after_first (by decide)) before.key,
    keep ran (frame after_first (by decide)) before.values,
    keep ran (frame after_first (by decide)) before.gradient,
    keep ran (frame after_first (by decide)) before.joined,
    keep ran (frame after_first (by decide)) before.normalizers⟩

private theorem after_second :
    (["candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43"] : List RegionName).all
      (fun r => (slice targetBody 549 123).all (avoids r)) = Bool.true := by decide +kernel

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute_backward (rest : Algebra Word) (a : State Word) (saved : CandidateForward.Ready a)
    (coeff : CandidateHeadGradientWords.Coefficients a) :
    ∃ t, Trace (backend rest) limits (slice targetBody 426 261) a t ∧ CandidateGradientJoin.Ready t ∧
      CandidateHeadGradientWords.Coefficients t := by
  obtain ⟨b, firstRun, first⟩ := CandidateBackwardPass.execute rest .first a saved
  obtain ⟨c, secondRun, second⟩ := CandidateBackwardPass.execute rest .second b (preserve_forward firstRun saved)
  have retained : CandidateBackwardPass.Ready .first c :=
    ⟨keep secondRun (frame after_second (by decide)) first.query,
      keep secondRun (frame after_second (by decide)) first.key,
      keep secondRun (frame after_second (by decide)) first.value⟩
  obtain ⟨t, joined, values⟩ := CandidateGradientJoin.execute rest c retained second
  have ran := pin (firstRun.concat (secondRun.concat joined)) joined_layout
  exact ⟨t, ran, values, keep ran (by decide +kernel) coeff⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (rotation : CandidateRotary.Ready s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 256 431) s t ∧ CandidateGradientJoin.Ready t ∧
      CandidateHeadGradientWords.Coefficients t := by
  obtain ⟨a, forward, saved⟩ := CandidateForward.execute rest s rotation
  obtain ⟨t, backward, gradients, coefficients⟩ := execute_backward rest a saved
    (keep forward (by decide +kernel) rotation.keyHeads)
  exact ⟨t, pin (forward.concat backward) layout, gradients, coefficients⟩

#axiomsClean execute_backward
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateGradientPrefix
