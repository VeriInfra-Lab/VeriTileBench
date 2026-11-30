import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateBindings

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000

private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev current := Kernels.candidate.surfaceBody

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (prefixProof : ProgramCorrespondence names a b) (tail : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction prefixProof with
  | empty => exact tail
  | cons step remaining ih => exact .cons step ih

def firstWeightsNames : Renaming :=
  ⟨(List.formPerm (["r62_lane", "r64_lane"] : List RegName))
      |>.trans (List.formPerm (["r62_maximum", "r64_maximum"] : List RegName))
      |>.trans (List.formPerm (["r62_row_values", "r64_row_values"] : List RegName))
      |>.trans (List.formPerm (["r62_total", "r64_total"] : List RegName))
      |>.trans (List.formPerm (["r62_value", "r64_value"] : List RegName))
      |>.trans (List.formPerm (["r62_weights", "r64_weights"] : List RegName))
      |>.trans (List.formPerm (["r62_z", "r64_z"] : List RegName))
      |>.trans (List.formPerm (["r63_value", "r65_value"] : List RegName))
      |>.trans (List.formPerm (["r63_z", "r65_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_26"] : List RegionName))⟩

theorem firstWeights : ProgramCorrespondence firstWeightsNames ((donor.drop 319).take 16) ((current.drop 329).take 16) := by
  prove_reduction_correspondence

#axiomsClean firstWeights

def firstValueNames : Renaming :=
  ⟨(List.formPerm (["r64_col", "r66_col"] : List RegName))
      |>.trans (List.formPerm (["r64_lane", "r66_lane"] : List RegName))
      |>.trans (List.formPerm (["r64_left", "r66_left"] : List RegName))
      |>.trans (List.formPerm (["r64_right", "r66_right"] : List RegName))
      |>.trans (List.formPerm (["r64_row", "r66_row"] : List RegName))
      |>.trans (List.formPerm (["r64_value", "r66_value"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_26"] : List RegionName))⟩

theorem firstValue : ProgramCorrespondence firstValueNames ((donor.drop 335).take 8) ((current.drop 345).take 8) := by
  prove_register_correspondence

#axiomsClean firstValue

def secondScoresNames : Renaming :=
  ⟨(List.formPerm (["r65_value", "r68_value", "r71_value", "r74_value", "r77_value"] : List RegName))
      |>.trans (List.formPerm (["r65_z", "r68_z", "r71_z", "r74_z", "r77_z"] : List RegName))
      |>.trans (List.formPerm (["r66_value", "r69_value", "r72_value", "r75_value", "r78_value"] : List RegName))
      |>.trans (List.formPerm (["r66_z", "r69_z", "r72_z", "r75_z", "r78_z"] : List RegName))
      |>.trans (List.formPerm (["r67_col", "r70_col", "r73_col"] : List RegName))
      |>.trans (List.formPerm (["r67_group", "r70_group"] : List RegName))
      |>.trans (List.formPerm (["r67_lane", "r70_lane", "r73_lane"] : List RegName))
      |>.trans (List.formPerm (["r67_left", "r70_left", "r73_left"] : List RegName))
      |>.trans (List.formPerm (["r67_right", "r70_right", "r73_right"] : List RegName))
      |>.trans (List.formPerm (["r67_row", "r70_row", "r73_row"] : List RegName))
      |>.trans (List.formPerm (["r67_value", "r70_value", "r73_value", "r76_value", "r79_value"] : List RegName))
      |>.trans (List.formPerm (["r73_z", "r76_z", "r79_z"] : List RegName)),
    (List.formPerm (["candidate_vmul_20", "candidate_vmul_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_25", "candidate_vto_copy_27", "candidate_vto_copy_29"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_26", "candidate_vto_copy_28", "candidate_vto_copy_30"] : List RegionName))⟩

private theorem secondScoresBlock1 : ProgramCorrespondence secondScoresNames ((donor.drop 343).take 32) ((current.drop 364).take 32) := by
  prove_register_correspondence

private theorem secondScoresBlock2 : ProgramCorrespondence secondScoresNames ((donor.drop 375).take 27) ((current.drop 396).take 27) := by
  prove_register_correspondence

private theorem secondScoresDonor : ((donor.drop 343).take 32) ++ ((donor.drop 375).take 27) = ((donor.drop 343).take 59) := rfl
private theorem secondScoresCurrent : ((current.drop 364).take 32) ++ ((current.drop 396).take 27) = ((current.drop 364).take 59) := rfl

theorem secondScores : ProgramCorrespondence secondScoresNames ((donor.drop 343).take 59) ((current.drop 364).take 59) := by
  rw [← secondScoresDonor, ← secondScoresCurrent]
  exact join secondScoresBlock1 secondScoresBlock2

#axiomsClean secondScores

def secondWeightsNames : Renaming :=
  ⟨(List.formPerm (["r77_lane", "r80_lane"] : List RegName))
      |>.trans (List.formPerm (["r77_maximum", "r80_maximum"] : List RegName))
      |>.trans (List.formPerm (["r77_row_values", "r80_row_values"] : List RegName))
      |>.trans (List.formPerm (["r77_total", "r80_total"] : List RegName))
      |>.trans (List.formPerm (["r77_value", "r80_value"] : List RegName))
      |>.trans (List.formPerm (["r77_weights", "r80_weights"] : List RegName))
      |>.trans (List.formPerm (["r77_z", "r80_z"] : List RegName))
      |>.trans (List.formPerm (["r78_value", "r81_value"] : List RegName))
      |>.trans (List.formPerm (["r78_z", "r81_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_31"] : List RegionName))⟩

theorem secondWeights : ProgramCorrespondence secondWeightsNames ((donor.drop 402).take 16) ((current.drop 423).take 16) := by
  prove_reduction_correspondence

#axiomsClean secondWeights

def secondValueNames : Renaming :=
  ⟨(List.formPerm (["r79_col", "r82_col"] : List RegName))
      |>.trans (List.formPerm (["r79_lane", "r82_lane"] : List RegName))
      |>.trans (List.formPerm (["r79_left", "r82_left"] : List RegName))
      |>.trans (List.formPerm (["r79_right", "r82_right"] : List RegName))
      |>.trans (List.formPerm (["r79_row", "r82_row"] : List RegName))
      |>.trans (List.formPerm (["r79_value", "r82_value"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_29", "candidate_vto_copy_31"] : List RegionName))⟩

theorem secondValue : ProgramCorrespondence secondValueNames ((donor.drop 418).take 8) ((current.drop 439).take 8) := by
  prove_register_correspondence

#axiomsClean secondValue

def concatValuesNames : Renaming :=
  ⟨(List.formPerm (["r80_value", "r84_value"] : List RegName))
      |>.trans (List.formPerm (["r80_z", "r84_z"] : List RegName)),
    Equiv.refl _⟩

theorem concatValues : ProgramCorrespondence concatValuesNames ((donor.drop 426).take 5) ((current.drop 458).take 5) := by
  prove_register_correspondence

#axiomsClean concatValues

def headsNames : Renaming :=
  ⟨(List.formPerm (["r81_col", "r97_col"] : List RegName))
      |>.trans (List.formPerm (["r81_group", "r97_group"] : List RegName))
      |>.trans (List.formPerm (["r81_lane", "r97_lane"] : List RegName))
      |>.trans (List.formPerm (["r81_left", "r97_left"] : List RegName))
      |>.trans (List.formPerm (["r81_right", "r97_right"] : List RegName))
      |>.trans (List.formPerm (["r81_row", "r97_row"] : List RegName))
      |>.trans (List.formPerm (["r81_value", "r97_value"] : List RegName)),
    (List.formPerm (["candidate_vcat_2", "candidate_vto_copy_34"] : List RegionName))⟩

theorem heads : ProgramCorrespondence headsNames ((donor.drop 431).take 4) ((current.drop 520).take 4) := by
  prove_register_correspondence

#axiomsClean heads

def outputNames : Renaming :=
  ⟨(List.formPerm (["r82_col", "r98_col"] : List RegName))
      |>.trans (List.formPerm (["r82_lane", "r98_lane"] : List RegName))
      |>.trans (List.formPerm (["r82_left", "r98_left"] : List RegName))
      |>.trans (List.formPerm (["r82_right", "r98_right"] : List RegName))
      |>.trans (List.formPerm (["r82_row", "r98_row"] : List RegName))
      |>.trans (List.formPerm (["r82_value", "r98_value"] : List RegName)),
    Equiv.refl _⟩

theorem output : ProgramCorrespondence outputNames ((donor.drop 435).take 12) ((current.drop 524).take 12) := by
  prove_register_correspondence

#axiomsClean output

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.CandidateBindings
