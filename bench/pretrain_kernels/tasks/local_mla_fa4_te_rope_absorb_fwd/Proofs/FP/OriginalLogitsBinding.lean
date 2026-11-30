import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalLogitsBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev current := Kernels.original.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r55_value", "r69_value"] : List RegName))
      |>.trans (List.formPerm (["r55_z", "r69_z"] : List RegName))
      |>.trans (List.formPerm (["r56_value", "r70_value"] : List RegName))
      |>.trans (List.formPerm (["r56_z", "r70_z"] : List RegName))
      |>.trans (List.formPerm (["r57_value", "r71_value"] : List RegName))
      |>.trans (List.formPerm (["r57_z", "r71_z"] : List RegName))
      |>.trans (List.formPerm (["r58_lane", "r72_lane"] : List RegName))
      |>.trans (List.formPerm (["r58_maximum", "r72_maximum"] : List RegName))
      |>.trans (List.formPerm (["r58_row_values", "r72_row_values"] : List RegName))
      |>.trans (List.formPerm (["r58_total", "r72_total"] : List RegName))
      |>.trans (List.formPerm (["r58_value", "r72_value"] : List RegName))
      |>.trans (List.formPerm (["r58_weights", "r72_weights"] : List RegName))
      |>.trans (List.formPerm (["r58_z", "r72_z"] : List RegName)),
    (List.formPerm (["vbmm", "vbmm_2"] : List RegionName))
      |>.trans (List.formPerm (["vmul_19", "vmul_25"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_20", "vto_copy_24"] : List RegionName))⟩

private theorem part0 : ProgramCorrespondence names ((donor.drop 287).take 26) ((current.drop 356).take 26) := by
  prove_reduction_correspondence

#axiomsClean part0

private theorem donor_slices : ((donor.drop 287).take 26) = ((donor.drop 287).take 26) := rfl
private theorem current_slices : ((current.drop 356).take 26) = ((current.drop 356).take 26) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 287).take 26) ((current.drop 356).take 26) := by
  rw [← donor_slices, ← current_slices]
  exact part0

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["vadd_6", "vbmm", "vmasked_fill", "vmul_19", "vsoftmax",
   "vto_copy_20"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 287).take 26) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 287).take 26) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 287).take 26) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact capacity0 M

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalLogitsBinding
