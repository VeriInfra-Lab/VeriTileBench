import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalDotBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev current := Kernels.original.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r54_col", "r68_col"] : List RegName))
      |>.trans (List.formPerm (["r54_group", "r68_group"] : List RegName))
      |>.trans (List.formPerm (["r54_lane", "r68_lane"] : List RegName))
      |>.trans (List.formPerm (["r54_left", "r68_left"] : List RegName))
      |>.trans (List.formPerm (["r54_right", "r68_right"] : List RegName))
      |>.trans (List.formPerm (["r54_row", "r68_row"] : List RegName))
      |>.trans (List.formPerm (["r54_value", "r68_value"] : List RegName)),
    (List.formPerm (["vbmm", "vbmm_2"] : List RegionName))
      |>.trans (List.formPerm (["vcat_2", "vcat_4"] : List RegionName))
      |>.trans (List.formPerm (["vcat_3", "vcat_5"] : List RegionName))⟩

private theorem part0 : ProgramCorrespondence names ((donor.drop 283).take 4) ((current.drop 352).take 4) := by
  prove_register_correspondence

#axiomsClean part0

private theorem donor_slices : ((donor.drop 283).take 4) = ((donor.drop 283).take 4) := rfl
private theorem current_slices : ((current.drop 352).take 4) = ((current.drop 352).take 4) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 283).take 4) ((current.drop 352).take 4) := by
  rw [← donor_slices, ← current_slices]
  exact part0

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["vbmm", "vcat_2", "vcat_3"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 283).take 4) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 283).take 4) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 283).take 4) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact capacity0 M

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalDotBinding
