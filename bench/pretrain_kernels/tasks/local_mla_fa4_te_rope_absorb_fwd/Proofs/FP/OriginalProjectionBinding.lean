import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalProjectionBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev current := Kernels.original.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r16_value", "r30_value", "r44_value"] : List RegName))
      |>.trans (List.formPerm (["r16_z", "r30_z", "r44_z"] : List RegName))
      |>.trans (List.formPerm (["r17_value", "r31_value", "r45_value"] : List RegName))
      |>.trans (List.formPerm (["r17_z", "r31_z", "r45_z"] : List RegName))
      |>.trans (List.formPerm (["r18_col", "r32_col"] : List RegName))
      |>.trans (List.formPerm (["r18_lane", "r32_lane"] : List RegName))
      |>.trans (List.formPerm (["r18_left", "r32_left"] : List RegName))
      |>.trans (List.formPerm (["r18_right", "r32_right"] : List RegName))
      |>.trans (List.formPerm (["r18_row", "r32_row"] : List RegName))
      |>.trans (List.formPerm (["r18_value", "r32_value", "r46_value"] : List RegName))
      |>.trans (List.formPerm (["r19_value", "r33_value", "r47_value"] : List RegName))
      |>.trans (List.formPerm (["r19_z", "r33_z", "r47_z"] : List RegName))
      |>.trans (List.formPerm (["r20_value", "r34_value", "r48_value"] : List RegName))
      |>.trans (List.formPerm (["r20_z", "r34_z", "r48_z"] : List RegName))
      |>.trans (List.formPerm (["r21_lane", "r35_lane"] : List RegName))
      |>.trans (List.formPerm (["r21_value", "r35_value", "r49_value"] : List RegName))
      |>.trans (List.formPerm (["r21_z", "r35_z", "r49_z"] : List RegName))
      |>.trans (List.formPerm (["r22_value", "r36_value", "r50_value"] : List RegName))
      |>.trans (List.formPerm (["r22_z", "r36_z", "r50_z"] : List RegName))
      |>.trans (List.formPerm (["r23_value", "r37_value", "r51_value"] : List RegName))
      |>.trans (List.formPerm (["r23_z", "r37_z"] : List RegName))
      |>.trans (List.formPerm (["r24_value", "r38_value"] : List RegName))
      |>.trans (List.formPerm (["r24_z", "r38_z"] : List RegName))
      |>.trans (List.formPerm (["r25_value", "r39_value"] : List RegName))
      |>.trans (List.formPerm (["r25_z", "r39_z"] : List RegName))
      |>.trans (List.formPerm (["r26_value", "r40_value"] : List RegName))
      |>.trans (List.formPerm (["r26_z", "r40_z"] : List RegName))
      |>.trans (List.formPerm (["r27_col", "r41_col"] : List RegName))
      |>.trans (List.formPerm (["r27_lane", "r41_lane"] : List RegName))
      |>.trans (List.formPerm (["r27_left", "r41_left"] : List RegName))
      |>.trans (List.formPerm (["r27_right", "r41_right"] : List RegName))
      |>.trans (List.formPerm (["r27_row", "r41_row"] : List RegName))
      |>.trans (List.formPerm (["r27_value", "r41_value"] : List RegName))
      |>.trans (List.formPerm (["r28_col", "r42_col"] : List RegName))
      |>.trans (List.formPerm (["r28_lane", "r42_lane"] : List RegName))
      |>.trans (List.formPerm (["r28_left", "r42_left"] : List RegName))
      |>.trans (List.formPerm (["r28_right", "r42_right"] : List RegName))
      |>.trans (List.formPerm (["r28_row", "r42_row"] : List RegName))
      |>.trans (List.formPerm (["r28_value", "r42_value"] : List RegName))
      |>.trans (List.formPerm (["r29_value", "r43_value"] : List RegName))
      |>.trans (List.formPerm (["r29_z", "r43_z"] : List RegName))
      |>.trans (List.formPerm (["r31_lane", "r45_lane"] : List RegName))
      |>.trans (List.formPerm (["r32_z", "r46_z"] : List RegName))
      |>.trans (List.formPerm (["r37_col", "r51_col"] : List RegName))
      |>.trans (List.formPerm (["r37_lane", "r51_lane"] : List RegName))
      |>.trans (List.formPerm (["r37_left", "r51_left"] : List RegName))
      |>.trans (List.formPerm (["r37_right", "r51_right"] : List RegName))
      |>.trans (List.formPerm (["r37_row", "r51_row"] : List RegName)),
    (List.formPerm (["vmul_10", "vmul_16"] : List RegionName))
      |>.trans (List.formPerm (["vmul_13", "vmul_7"] : List RegionName))
      |>.trans (List.formPerm (["vmul_14", "vmul_8"] : List RegionName))
      |>.trans (List.formPerm (["vmul_15", "vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["vpow_1", "vpow_3"] : List RegionName))
      |>.trans (List.formPerm (["vpow_2", "vpow_4"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_16", "vto_copy_20"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_17", "vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_18", "vto_copy_22"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_19", "vto_copy_23"] : List RegionName))⟩

private theorem join {namesToJoin : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence namesToJoin a b) (later : ProgramCorrespondence namesToJoin c d) :
    ProgramCorrespondence namesToJoin (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact later
  | cons step tail ih => exact .cons step ih

private theorem part0 : ProgramCorrespondence names ((donor.drop 80).take 27) ((current.drop 149).take 27) := by
  prove_register_correspondence

#axiomsClean part0

private theorem part1 : ProgramCorrespondence names ((donor.drop 107).take 26) ((current.drop 176).take 26) := by
  prove_register_correspondence

#axiomsClean part1

private theorem part2 : ProgramCorrespondence names ((donor.drop 133).take 26) ((current.drop 202).take 26) := by
  prove_register_correspondence

#axiomsClean part2

private theorem part3 : ProgramCorrespondence names ((donor.drop 159).take 26) ((current.drop 228).take 26) := by
  prove_register_correspondence

#axiomsClean part3

private theorem part4 : ProgramCorrespondence names ((donor.drop 185).take 18) ((current.drop 254).take 18) := by
  prove_register_correspondence

#axiomsClean part4

private theorem donor_slices : ((donor.drop 80).take 27) ++ (((donor.drop 107).take 26) ++ (((donor.drop 133).take 26) ++ (((donor.drop 159).take 26) ++ (((donor.drop 185).take 18))))) = ((donor.drop 80).take 123) := rfl
private theorem current_slices : ((current.drop 149).take 27) ++ (((current.drop 176).take 26) ++ (((current.drop 202).take 26) ++ (((current.drop 228).take 26) ++ (((current.drop 254).take 18))))) = ((current.drop 149).take 123) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 80).take 123) ((current.drop 149).take 123) := by
  rw [← donor_slices, ← current_slices]
  exact join part0 (join part1 (join part2 (join part3 (part4))))

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["input0", "vadd_2", "vadd_3", "vmasked_fill", "vmean",
   "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3",
   "vmul_10", "vmul_7", "vmul_8", "vmul_9", "vpow_1",
   "vpow_2", "vrsqrt", "vrsqrt_1", "vto_copy", "vto_copy_1",
   "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19", "vto_copy_2",
   "vto_copy_3", "vto_copy_4", "vto_copy_5", "vtriu"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 80).take 27) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

private theorem capacity1 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 107).take 26) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity1

private theorem capacity2 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 133).take 26) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity2

private theorem capacity3 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 159).take 26) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity3

private theorem capacity4 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 185).take 18) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity4

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 80).take 123) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 80).take 123) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact append (capacity0 M) (append (capacity1 M) (append (capacity2 M) (append (capacity3 M) (capacity4 M))))

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OriginalProjectionBinding
