import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.FirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.SecondScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateScoreTransport

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open CandidateFrontSource

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
attribute [local irreducible] Transfers

abbrev dsinkBody := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody
abbrev dsinkBounds := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vbmm_4", "candidate_vbmm_6", "candidate_vbmm_8",
   "candidate_vcat", "candidate_vcat_1", "candidate_vcat_5", "candidate_vcat_6", "candidate_vgt_2",
   "candidate_vgt_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmm_1",
   "candidate_vmul_22", "candidate_vmul_23", "candidate_vsub_4", "candidate_vsub_5",
   "candidate_vto_copy_35", "candidate_vto_copy_36", "candidate_vto_copy_39", "candidate_vto_copy_40"]

private theorem capacity (r : RegionName) (present : r ∈ ports) :
    dsinkBounds r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (dsinkBounds p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)


private theorem first_source : slice dsinkBody 282 46 = slice donorBody 282 46 := rfl

private theorem first_bounds (M : Algebra Word) :
    Transfers M dsinkBounds (sourceBounds names limits) (slice dsinkBody 282 46) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem first (M : Algebra Word) (s t : State Word)
    (ran : Trace M dsinkBounds (slice dsinkBody 282 46) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 272 46) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice dsinkBody 282 46) (slice targetBody 272 46) :=
    first_source.symm ▸ FirstScores.correspondence
  have safe := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M dsinkBounds (sourceBounds names limits)
    _ (first_bounds M) _ ran.safe
  exact source.transfer_trace M limits s t ran.ran safe

#axiomsClean first

private theorem second_source : slice dsinkBody 369 36 = slice donorBody 369 36 := rfl

private theorem second_bounds (M : Algebra Word) :
    Transfers M dsinkBounds (sourceBounds names limits) (slice dsinkBody 369 36) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem second (M : Algebra Word) (s t : State Word)
    (ran : Trace M dsinkBounds (slice dsinkBody 369 36) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 349 36) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice dsinkBody 369 36) (slice targetBody 349 36) :=
    second_source.symm ▸ SecondScores.correspondence
  have safe := VeriTile.Triton.FP.AbsorbCandidateBounds.trace M dsinkBounds (sourceBounds names limits)
    _ (second_bounds M) _ ran.safe
  exact source.transfer_trace M limits s t ran.ran safe

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateScoreTransport
