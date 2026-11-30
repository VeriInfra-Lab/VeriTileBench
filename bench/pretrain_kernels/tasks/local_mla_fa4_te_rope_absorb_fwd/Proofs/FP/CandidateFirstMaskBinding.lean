import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateFirstMaskBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev current := Kernels.candidate.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r56_value", "r65_value"] : List RegName))
      |>.trans (List.formPerm (["r56_z", "r65_z"] : List RegName))
      |>.trans (List.formPerm (["r57_value", "r66_value"] : List RegName))
      |>.trans (List.formPerm (["r57_z", "r66_z"] : List RegName))
      |>.trans (List.formPerm (["r58_value", "r67_value"] : List RegName))
      |>.trans (List.formPerm (["r58_z", "r67_z"] : List RegName))
      |>.trans (List.formPerm (["r59_value", "r68_value"] : List RegName))
      |>.trans (List.formPerm (["r59_z", "r68_z"] : List RegName))
      |>.trans (List.formPerm (["r60_value", "r69_value"] : List RegName))
      |>.trans (List.formPerm (["r60_z", "r69_z"] : List RegName))
      |>.trans (List.formPerm (["r61_value", "r70_value"] : List RegName))
      |>.trans (List.formPerm (["r61_z", "r70_z"] : List RegName))
      |>.trans (List.formPerm (["r62_lane", "r71_lane"] : List RegName))
      |>.trans (List.formPerm (["r62_maximum", "r71_maximum"] : List RegName))
      |>.trans (List.formPerm (["r62_row_values", "r71_row_values"] : List RegName))
      |>.trans (List.formPerm (["r62_total", "r71_total"] : List RegName))
      |>.trans (List.formPerm (["r62_value", "r71_value"] : List RegName))
      |>.trans (List.formPerm (["r62_weights", "r71_weights"] : List RegName))
      |>.trans (List.formPerm (["r62_z", "r71_z"] : List RegName))
      |>.trans (List.formPerm (["r63_value", "r72_value"] : List RegName))
      |>.trans (List.formPerm (["r63_z", "r72_z"] : List RegName))
      |>.trans (List.formPerm (["r64_col", "r73_col"] : List RegName))
      |>.trans (List.formPerm (["r64_lane", "r73_lane"] : List RegName))
      |>.trans (List.formPerm (["r64_left", "r73_left"] : List RegName))
      |>.trans (List.formPerm (["r64_right", "r73_right"] : List RegName))
      |>.trans (List.formPerm (["r64_row", "r73_row"] : List RegName))
      |>.trans (List.formPerm (["r64_value", "r73_value"] : List RegName)),
    (List.formPerm (["candidate_vbmm_1", "candidate_vbmm_3"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_19", "candidate_vmul_23"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vsub", "candidate_vsub_2"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_23"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_32"] : List RegionName))⟩

private theorem join {namesToJoin : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence namesToJoin a b) (later : ProgramCorrespondence namesToJoin c d) :
    ProgramCorrespondence namesToJoin (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact later
  | cons step tail ih => exact .cons step ih

private theorem part0 : ProgramCorrespondence names ((donor.drop 292).take 27) ((current.drop 337).take 27) := by
  prove_register_correspondence

#axiomsClean part0

private theorem part1 : ProgramCorrespondence names ((donor.drop 319).take 24) ((current.drop 364).take 24) := by
  prove_reduction_correspondence

#axiomsClean part1

private theorem donor_slices : ((donor.drop 292).take 27) ++ (((donor.drop 319).take 24)) = ((donor.drop 292).take 51) := rfl
private theorem current_slices : ((current.drop 337).take 27) ++ (((current.drop 364).take 24)) = ((current.drop 337).take 51) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 292).take 51) ((current.drop 337).take 51) := by
  rw [← donor_slices, ← current_slices]
  exact join part0 (part1)

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["candidate_vadd_6", "candidate_vadd_7", "candidate_vbmm_1", "candidate_vgt", "candidate_vmasked_fill_2",
   "candidate_vmm_3", "candidate_vmm_4", "candidate_vmul_19", "candidate_vsoftmax", "candidate_vsub_2",
   "candidate_vto_copy_19", "candidate_vto_copy_24"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 292).take 27) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

private theorem capacity1 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 319).take 24) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity1

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 292).take 51) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 292).take 51) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact append (capacity0 M) (capacity1 M)

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateFirstMaskBinding
