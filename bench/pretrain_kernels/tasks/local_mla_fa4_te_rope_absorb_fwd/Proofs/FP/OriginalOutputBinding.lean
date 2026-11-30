import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalOutputBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev current := Kernels.original.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r59_value", "r73_value"] : List RegName))
      |>.trans (List.formPerm (["r59_z", "r73_z"] : List RegName))
      |>.trans (List.formPerm (["r60_col", "r74_col"] : List RegName))
      |>.trans (List.formPerm (["r60_group", "r74_group"] : List RegName))
      |>.trans (List.formPerm (["r60_lane", "r74_lane"] : List RegName))
      |>.trans (List.formPerm (["r60_left", "r74_left"] : List RegName))
      |>.trans (List.formPerm (["r60_right", "r74_right"] : List RegName))
      |>.trans (List.formPerm (["r60_row", "r74_row"] : List RegName))
      |>.trans (List.formPerm (["r60_value", "r74_value"] : List RegName))
      |>.trans (List.formPerm (["r61_col", "r75_col"] : List RegName))
      |>.trans (List.formPerm (["r61_lane", "r75_lane"] : List RegName))
      |>.trans (List.formPerm (["r61_left", "r75_left"] : List RegName))
      |>.trans (List.formPerm (["r61_right", "r75_right"] : List RegName))
      |>.trans (List.formPerm (["r61_row", "r75_row"] : List RegName))
      |>.trans (List.formPerm (["r61_value", "r75_value"] : List RegName)),
    (List.formPerm (["vbmm_1", "vbmm_3"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_21", "vto_copy_25"] : List RegionName))⟩

private theorem part0 : ProgramCorrespondence names ((donor.drop 313).take 21) ((current.drop 382).take 21) := by
  prove_register_correspondence

#axiomsClean part0

private theorem donor_slices : ((donor.drop 313).take 21) = ((donor.drop 313).take 21) := rfl
private theorem current_slices : ((current.drop 382).take 21) = ((current.drop 382).take 21) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 313).take 21) ((current.drop 382).take 21) := by
  rw [← donor_slices, ← current_slices]
  exact part0

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["out", "vbmm_1", "vmm_3", "vmm_4", "vsoftmax",
   "vto_copy_21", "vto_copy_6"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 313).take 21) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 313).take 21) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 313).take 21) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact capacity0 M

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalOutputBinding
