import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateLatentDotBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev current := Kernels.candidate.surfaceBody

def names : Renaming :=
  ⟨(List.formPerm (["r53_value", "r62_value"] : List RegName))
      |>.trans (List.formPerm (["r53_z", "r62_z"] : List RegName))
      |>.trans (List.formPerm (["r54_value", "r63_value"] : List RegName))
      |>.trans (List.formPerm (["r54_z", "r63_z"] : List RegName))
      |>.trans (List.formPerm (["r55_col", "r64_col"] : List RegName))
      |>.trans (List.formPerm (["r55_lane", "r64_lane"] : List RegName))
      |>.trans (List.formPerm (["r55_left", "r64_left"] : List RegName))
      |>.trans (List.formPerm (["r55_right", "r64_right"] : List RegName))
      |>.trans (List.formPerm (["r55_row", "r64_row"] : List RegName))
      |>.trans (List.formPerm (["r55_value", "r64_value"] : List RegName)),
    (List.formPerm (["candidate_vbmm", "candidate_vbmm_2"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_23", "candidate_vto_copy_31"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_22", "candidate_vto_copy_30"] : List RegionName))⟩

private theorem part0 : ProgramCorrespondence names ((donor.drop 274).take 18) ((current.drop 319).take 18) := by
  prove_register_correspondence

#axiomsClean part0

private theorem donor_slices : ((donor.drop 274).take 18) = ((donor.drop 274).take 18) := rfl
private theorem current_slices : ((current.drop 319).take 18) = ((current.drop 319).take 18) := rfl

theorem bind : ProgramCorrespondence names ((donor.drop 274).take 18) ((current.drop 319).take 18) := by
  rw [← donor_slices, ← current_slices]
  exact part0

#axiomsClean bind

private abbrev donorBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev targetBounds := RegisterRenaming.sourceBounds names BufferBounds.bounds

open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.PermutePair (Word)

attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["candidate_vbmm", "candidate_vmm_3", "candidate_vto_copy_19", "candidate_vto_copy_22", "candidate_vto_copy_23"]

private theorem same_capacity (port : RegionName) (member : port ∈ ports) :
    donorBounds port = targetBounds port := by
  have allPorts : ports.all (fun p => decide (donorBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allPorts port member)

private theorem capacity0 (M : Algebra Word) :
    Transfers M donorBounds targetBounds ((donor.drop 274).take 18) := by
  prove_bound_transfer same_capacity

#axiomsClean capacity0

theorem capacities (M : Algebra Word) (s : State Word)
    (safe : Safety.traceSafeList M donorBounds ((donor.drop 274).take 18) s) :
    Safety.traceSafeList M targetBounds ((donor.drop 274).take 18) s := by
  apply trace M donorBounds targetBounds _ _ s safe
  rw [← donor_slices]
  exact capacity0 M

#axiomsClean capacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateLatentDotBinding
