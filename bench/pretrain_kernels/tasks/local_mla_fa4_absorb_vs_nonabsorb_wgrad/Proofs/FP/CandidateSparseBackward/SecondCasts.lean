import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseBackward.Binding

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.SecondCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000
attribute [local irreducible] Transfers

def names : Renaming :=
  ⟨(List.formPerm (["r108_value", "r105_value"] : List RegName))
      |>.trans (List.formPerm (["r108_z", "r105_z"] : List RegName))
      |>.trans (List.formPerm (["r109_value", "r106_value", "r103_value"] : List RegName))
      |>.trans (List.formPerm (["r109_z", "r106_z", "r103_z"] : List RegName))
      |>.trans (List.formPerm (["r110_value", "r107_value", "r104_value"] : List RegName))
      |>.trans (List.formPerm (["r110_z", "r107_z", "r104_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49"] : List RegionName))⟩

private def ports : List RegionName :=
  ["candidate_vbmm_5", "candidate_vcat_3", "candidate_vcat_4", "candidate_vcat_5", "candidate_vmm_8", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

private theorem capacity (r : RegionName) (atPort : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r atPort)

private theorem allBinding :
    ProgramCorrespondence names (slice donorBody 549 25) (slice targetBody 535 25) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem allBounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 549 25) := by
  prove_bound_transfer capacity

attribute [local irreducible] relabel in
theorem all (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 549 25) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 535 25) s (relabel names t) :=
  transfer M _ _ s t allBinding (allBounds M) old

#axiomsClean all

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.CandidateSparseBackward.SecondCasts
