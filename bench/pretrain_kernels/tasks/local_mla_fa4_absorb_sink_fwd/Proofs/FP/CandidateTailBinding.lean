import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateTailBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private theorem append_correspondence {names : Renaming} {a b c d : List ComputeStmt}
    (left : ProgramCorrespondence names a b) (right : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction left with
  | empty => exact right
  | cons head tail ih => exact .cons head ih

def firstValueNames : Renaming :=
  ⟨(List.formPerm (["r64_col", "r68_col"] : List RegName))
      |>.trans (List.formPerm (["r64_lane", "r68_lane"] : List RegName))
      |>.trans (List.formPerm (["r64_left", "r68_left"] : List RegName))
      |>.trans (List.formPerm (["r64_right", "r68_right"] : List RegName))
      |>.trans (List.formPerm (["r64_row", "r68_row"] : List RegName))
      |>.trans (List.formPerm (["r64_value", "r68_value"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_27"] : List RegionName))⟩

theorem firstValue :
    ProgramCorrespondence firstValueNames ((donor.drop 335).take 8)
      ((Kernels.candidate.surfaceBody.drop 355).take 8) := by
  prove_register_correspondence

#axiomsClean firstValue

def secondScoreNames : Renaming :=
  ⟨(List.formPerm (["r65_value", "r69_value", "r73_value", "r77_value"] : List RegName))
      |>.trans (List.formPerm (["r65_z", "r69_z", "r73_z", "r77_z"] : List RegName))
      |>.trans (List.formPerm (["r66_value", "r70_value", "r74_value", "r78_value"] : List RegName))
      |>.trans (List.formPerm (["r66_z", "r70_z"] : List RegName))
      |>.trans (List.formPerm (["r67_col", "r71_col"] : List RegName))
      |>.trans (List.formPerm (["r67_group", "r71_group"] : List RegName))
      |>.trans (List.formPerm (["r67_lane", "r71_lane"] : List RegName))
      |>.trans (List.formPerm (["r67_left", "r71_left"] : List RegName))
      |>.trans (List.formPerm (["r67_right", "r71_right"] : List RegName))
      |>.trans (List.formPerm (["r67_row", "r71_row"] : List RegName))
      |>.trans (List.formPerm (["r67_value", "r71_value", "r75_value", "r79_value"] : List RegName))
      |>.trans (List.formPerm (["r68_value", "r72_value", "r76_value", "r80_value"] : List RegName))
      |>.trans (List.formPerm (["r68_z", "r72_z", "r76_z", "r80_z"] : List RegName))
      |>.trans (List.formPerm (["r70_col", "r74_col"] : List RegName))
      |>.trans (List.formPerm (["r70_lane", "r74_lane"] : List RegName))
      |>.trans (List.formPerm (["r70_left", "r74_left"] : List RegName))
      |>.trans (List.formPerm (["r70_right", "r74_right"] : List RegName))
      |>.trans (List.formPerm (["r70_row", "r74_row"] : List RegName))
      |>.trans (List.formPerm (["r71_z", "r75_z", "r79_z"] : List RegName))
      |>.trans (List.formPerm (["r74_z", "r78_z"] : List RegName)),
    (List.formPerm (["candidate_vmul_20", "candidate_vmul_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_25", "candidate_vto_copy_28", "candidate_vto_copy_31"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_26", "candidate_vto_copy_29"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_27", "candidate_vto_copy_30"] : List RegionName))⟩

private theorem secondScoreFront :
    ProgramCorrespondence secondScoreNames ((donor.drop 343).take 32)
      ((Kernels.candidate.surfaceBody.drop 363).take 32) := by
  prove_register_correspondence

private theorem secondScoreBack :
    ProgramCorrespondence secondScoreNames ((donor.drop 375).take 27)
      ((Kernels.candidate.surfaceBody.drop 395).take 27) := by
  prove_register_correspondence

theorem secondScore :
    ProgramCorrespondence secondScoreNames ((donor.drop 343).take 59)
      ((Kernels.candidate.surfaceBody.drop 363).take 59) := by
  have left : ((donor.drop 343).take 32) ++ ((donor.drop 375).take 27) =
      ((donor.drop 343).take 59) := rfl
  have right : ((Kernels.candidate.surfaceBody.drop 363).take 32) ++
      ((Kernels.candidate.surfaceBody.drop 395).take 27) =
      ((Kernels.candidate.surfaceBody.drop 363).take 59) := rfl
  rw [← left, ← right]
  exact append_correspondence secondScoreFront secondScoreBack

#axiomsClean secondScore

def suffixNames : Renaming :=
  ⟨(List.formPerm (["r79_col", "r85_col"] : List RegName))
      |>.trans (List.formPerm (["r79_lane", "r85_lane"] : List RegName))
      |>.trans (List.formPerm (["r79_left", "r85_left"] : List RegName))
      |>.trans (List.formPerm (["r79_right", "r85_right"] : List RegName))
      |>.trans (List.formPerm (["r79_row", "r85_row"] : List RegName))
      |>.trans (List.formPerm (["r79_value", "r85_value"] : List RegName))
      |>.trans (List.formPerm (["r80_value", "r86_value"] : List RegName))
      |>.trans (List.formPerm (["r80_z", "r86_z"] : List RegName))
      |>.trans (List.formPerm (["r81_col", "r87_col"] : List RegName))
      |>.trans (List.formPerm (["r81_group", "r87_group"] : List RegName))
      |>.trans (List.formPerm (["r81_lane", "r87_lane"] : List RegName))
      |>.trans (List.formPerm (["r81_left", "r87_left"] : List RegName))
      |>.trans (List.formPerm (["r81_right", "r87_right"] : List RegName))
      |>.trans (List.formPerm (["r81_row", "r87_row"] : List RegName))
      |>.trans (List.formPerm (["r81_value", "r87_value"] : List RegName))
      |>.trans (List.formPerm (["r82_col", "r88_col"] : List RegName))
      |>.trans (List.formPerm (["r82_lane", "r88_lane"] : List RegName))
      |>.trans (List.formPerm (["r82_left", "r88_left"] : List RegName))
      |>.trans (List.formPerm (["r82_right", "r88_right"] : List RegName))
      |>.trans (List.formPerm (["r82_row", "r88_row"] : List RegName))
      |>.trans (List.formPerm (["r82_value", "r88_value"] : List RegName)),
    (List.formPerm (["candidate_vcat_2", "candidate_vcat_4"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_33"] : List RegionName))⟩

theorem suffix :
    ProgramCorrespondence suffixNames ((donor.drop 418).take 29)
      ((Kernels.candidate.surfaceBody.drop 448).take 29) := by
  prove_register_correspondence

#axiomsClean suffix

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.CandidateTailBinding
