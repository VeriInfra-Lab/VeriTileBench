import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateSecondAttentionBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev current := Kernels.candidate.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r67_col", "r76_col"] : List RegName))
      |>.trans (List.formPerm (["r67_group", "r76_group"] : List RegName))
      |>.trans (List.formPerm (["r67_lane", "r76_lane"] : List RegName))
      |>.trans (List.formPerm (["r67_left", "r76_left"] : List RegName))
      |>.trans (List.formPerm (["r67_right", "r76_right"] : List RegName))
      |>.trans (List.formPerm (["r67_row", "r76_row"] : List RegName))
      |>.trans (List.formPerm (["r67_value", "r76_value", "r85_value"] : List RegName))
      |>.trans (List.formPerm (["r68_value", "r77_value", "r86_value"] : List RegName))
      |>.trans (List.formPerm (["r68_z", "r77_z", "r86_z"] : List RegName))
      |>.trans (List.formPerm (["r69_value", "r78_value", "r87_value"] : List RegName))
      |>.trans (List.formPerm (["r69_z", "r78_z", "r87_z"] : List RegName))
      |>.trans (List.formPerm (["r70_col", "r79_col"] : List RegName))
      |>.trans (List.formPerm (["r70_lane", "r79_lane"] : List RegName))
      |>.trans (List.formPerm (["r70_left", "r79_left"] : List RegName))
      |>.trans (List.formPerm (["r70_right", "r79_right"] : List RegName))
      |>.trans (List.formPerm (["r70_row", "r79_row"] : List RegName))
      |>.trans (List.formPerm (["r70_value", "r79_value"] : List RegName))
      |>.trans (List.formPerm (["r71_value", "r80_value"] : List RegName))
      |>.trans (List.formPerm (["r71_z", "r80_z"] : List RegName))
      |>.trans (List.formPerm (["r72_value", "r81_value"] : List RegName))
      |>.trans (List.formPerm (["r72_z", "r81_z"] : List RegName))
      |>.trans (List.formPerm (["r73_value", "r82_value"] : List RegName))
      |>.trans (List.formPerm (["r73_z", "r82_z"] : List RegName))
      |>.trans (List.formPerm (["r74_value", "r83_value"] : List RegName))
      |>.trans (List.formPerm (["r74_z", "r83_z"] : List RegName))
      |>.trans (List.formPerm (["r75_value", "r84_value"] : List RegName))
      |>.trans (List.formPerm (["r75_z", "r84_z"] : List RegName))
      |>.trans (List.formPerm (["r76_z", "r85_z"] : List RegName))
      |>.trans (List.formPerm (["r77_lane", "r86_lane"] : List RegName))
      |>.trans (List.formPerm (["r77_maximum", "r86_maximum"] : List RegName))
      |>.trans (List.formPerm (["r77_row_values", "r86_row_values"] : List RegName))
      |>.trans (List.formPerm (["r77_total", "r86_total"] : List RegName))
      |>.trans (List.formPerm (["r77_weights", "r86_weights"] : List RegName)),
    (List.formPerm (["candidate_vbmm", "candidate_vbmm_2", "candidate_vbmm_4"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_20", "candidate_vmul_24"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vsub_1", "candidate_vsub_3"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_23"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_25", "candidate_vto_copy_33"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_26", "candidate_vto_copy_34"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_27", "candidate_vto_copy_35"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_28", "candidate_vto_copy_36"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_37"] : List RegionName))⟩

private theorem join {namesToJoin : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence namesToJoin a b) (later : ProgramCorrespondence namesToJoin c d) :
    ProgramCorrespondence namesToJoin (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact later
  | cons step tail ih => exact .cons step ih

private theorem part0 : ProgramCorrespondence names ((donor.drop 353).take 27) ((current.drop 398).take 27) := by
  prove_register_correspondence

#axiomsClean part0

private theorem part1 : ProgramCorrespondence names ((donor.drop 380).take 22) ((current.drop 425).take 22) := by
  prove_register_correspondence

#axiomsClean part1

private theorem part2 : ProgramCorrespondence names ((donor.drop 402).take 16) ((current.drop 447).take 16) := by
  prove_reduction_correspondence

#axiomsClean part2

private theorem donor_slices : ((donor.drop 353).take 27) ++ (((donor.drop 380).take 22) ++ (((donor.drop 402).take 16))) = ((donor.drop 353).take 65) := rfl
private theorem current_slices : ((current.drop 398).take 27) ++ (((current.drop 425).take 22) ++ (((current.drop 447).take 16))) = ((current.drop 398).take 65) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 353).take 65) ((current.drop 398).take 65) := by
  rw [← donor_slices, ← current_slices]
  exact join part0 (join part1 (part2))

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm", "candidate_vbmm_2", "candidate_vgt_1",
   "candidate_vmasked_fill_3", "candidate_vmm_5", "candidate_vmul_20", "candidate_vsoftmax_1", "candidate_vsub_3",
   "candidate_vto_copy_19", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28",
   "candidate_vto_copy_29"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 353).take 27) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

private theorem capacity1 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 380).take 22) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity1

private theorem capacity2 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 402).take 16) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity2

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 353).take 65) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 353).take 65) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact append (capacity0 M) (append (capacity1 M) (capacity2 M))

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateSecondAttentionBinding
