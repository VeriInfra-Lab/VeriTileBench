import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateProjectionBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev current := Kernels.candidate.surfaceBody

def names : Renaming :=
  ⟨Equiv.refl _,
    (List.formPerm (["candidate_vmul_10", "candidate_vmul_16"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_13", "candidate_vmul_7"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_14", "candidate_vmul_8"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vmul_15", "candidate_vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vpow_1", "candidate_vpow_3"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vpow_2", "candidate_vpow_4"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_16", "candidate_vto_copy_20"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_17", "candidate_vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_18", "candidate_vto_copy_22"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_23"] : List RegionName))⟩

private theorem join {namesToJoin : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence namesToJoin a b) (later : ProgramCorrespondence namesToJoin c d) :
    ProgramCorrespondence namesToJoin (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact later
  | cons step tail ih => exact .cons step ih

private theorem part0 : ProgramCorrespondence names ((donor.drop 0).take 30) ((current.drop 0).take 30) := by
  prove_register_correspondence

#axiomsClean part0

private theorem part1 : ProgramCorrespondence names ((donor.drop 30).take 30) ((current.drop 30).take 30) := by
  prove_register_correspondence

#axiomsClean part1

private theorem part2 : ProgramCorrespondence names ((donor.drop 60).take 28) ((current.drop 60).take 28) := by
  prove_register_correspondence

#axiomsClean part2

private theorem part3 : ProgramCorrespondence names ((donor.drop 88).take 26) ((current.drop 88).take 26) := by
  prove_register_correspondence

#axiomsClean part3

private theorem part4 : ProgramCorrespondence names ((donor.drop 114).take 23) ((current.drop 114).take 23) := by
  prove_register_correspondence

#axiomsClean part4

private theorem part5 : ProgramCorrespondence names ((donor.drop 137).take 29) ((current.drop 137).take 29) := by
  prove_register_correspondence

#axiomsClean part5

private theorem part6 : ProgramCorrespondence names ((donor.drop 166).take 20) ((current.drop 166).take 20) := by
  prove_register_correspondence

#axiomsClean part6

private theorem donor_slices : ((donor.drop 0).take 30) ++ (((donor.drop 30).take 30) ++ (((donor.drop 60).take 28) ++ (((donor.drop 88).take 26) ++ (((donor.drop 114).take 23) ++ (((donor.drop 137).take 29) ++ (((donor.drop 166).take 20))))))) = (donor.take 186) := rfl
private theorem current_slices : ((current.drop 0).take 30) ++ (((current.drop 30).take 30) ++ (((current.drop 60).take 28) ++ (((current.drop 88).take 26) ++ (((current.drop 114).take 23) ++ (((current.drop 137).take 29) ++ (((current.drop 166).take 20))))))) = (current.take 186) := rfl

theorem bind : ProgramCorrespondence names (donor.take 186) (current.take 186) := by
  rw [← donor_slices, ← current_slices]
  exact join part0 (join part1 (join part2 (join part3 (join part4 (join part5 (part6))))))

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3", "candidate_vmean",
   "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul",
   "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_2", "candidate_vmul_3", "candidate_vmul_4",
   "candidate_vmul_5", "candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9",
   "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_16", "candidate_vto_copy_17", "candidate_vto_copy_18", "candidate_vto_copy_19",
   "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6",
   "input0", "parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 0).take 30) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

private theorem capacity1 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 30).take 30) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity1

private theorem capacity2 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 60).take 28) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity2

private theorem capacity3 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 88).take 26) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity3

private theorem capacity4 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 114).take 23) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity4

private theorem capacity5 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 137).take 29) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity5

private theorem capacity6 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 166).take 20) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity6

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds (donor.take 186) s) :
    Safety.traceSafeList M targetBounds (donor.take 186) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact append (capacity0 M) (append (capacity1 M) (append (capacity2 M) (append (capacity3 M) (append (capacity4 M) (append (capacity5 M) (capacity6 M))))))

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateProjectionBinding
