import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateSuffixBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev current := Kernels.candidate.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r79_col", "r88_col"] : List RegName))
      |>.trans (List.formPerm (["r79_lane", "r88_lane"] : List RegName))
      |>.trans (List.formPerm (["r79_left", "r88_left"] : List RegName))
      |>.trans (List.formPerm (["r79_right", "r88_right"] : List RegName))
      |>.trans (List.formPerm (["r79_row", "r88_row"] : List RegName))
      |>.trans (List.formPerm (["r79_value", "r88_value"] : List RegName))
      |>.trans (List.formPerm (["r80_value", "r89_value"] : List RegName))
      |>.trans (List.formPerm (["r80_z", "r89_z"] : List RegName))
      |>.trans (List.formPerm (["r81_col", "r90_col"] : List RegName))
      |>.trans (List.formPerm (["r81_group", "r90_group"] : List RegName))
      |>.trans (List.formPerm (["r81_lane", "r90_lane"] : List RegName))
      |>.trans (List.formPerm (["r81_left", "r90_left"] : List RegName))
      |>.trans (List.formPerm (["r81_right", "r90_right"] : List RegName))
      |>.trans (List.formPerm (["r81_row", "r90_row"] : List RegName))
      |>.trans (List.formPerm (["r81_value", "r90_value"] : List RegName))
      |>.trans (List.formPerm (["r82_col", "r91_col"] : List RegName))
      |>.trans (List.formPerm (["r82_lane", "r91_lane"] : List RegName))
      |>.trans (List.formPerm (["r82_left", "r91_left"] : List RegName))
      |>.trans (List.formPerm (["r82_right", "r91_right"] : List RegName))
      |>.trans (List.formPerm (["r82_row", "r91_row"] : List RegName))
      |>.trans (List.formPerm (["r82_value", "r91_value"] : List RegName)),
    (List.formPerm (["candidate_vbmm_3", "candidate_vbmm_5"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_23"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_37"] : List RegionName))⟩

private theorem part0 : ProgramCorrespondence names ((donor.drop 418).take 29) ((current.drop 463).take 29) := by
  prove_register_correspondence

#axiomsClean part0

private theorem donor_slices : ((donor.drop 418).take 29) = ((donor.drop 418).take 29) := rfl
private theorem current_slices : ((current.drop 463).take 29) = ((current.drop 463).take 29) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 418).take 29) ((current.drop 463).take 29) := by
  rw [← donor_slices, ← current_slices]
  exact part0

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["candidate_vbmm_3", "candidate_vcat_2", "candidate_vmm_4", "candidate_vmm_6", "candidate_vmm_7",
   "candidate_vto_copy_19", "candidate_vto_copy_29", "candidate_vto_copy_5", "candidate_vto_copy_6", "out"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 418).take 29) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 418).take 29) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 418).take 29) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact capacity0 M

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateSuffixBinding
