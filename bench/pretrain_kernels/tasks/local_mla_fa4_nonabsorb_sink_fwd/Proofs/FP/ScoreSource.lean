import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ScoreSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000
set_option pp.maxSteps 250


def originalScoreNames : Renaming :=
  ⟨(List.formPerm (["r52_value", "r54_value", "r56_value", "r58_value"] : List RegName))
      |>.trans (List.formPerm (["r52_z", "r54_z"] : List RegName))
      |>.trans (List.formPerm (["r53_value", "r55_value", "r57_value"] : List RegName))
      |>.trans (List.formPerm (["r53_z", "r55_z", "r57_z"] : List RegName))
      |>.trans (List.formPerm (["r54_col", "r56_col"] : List RegName))
      |>.trans (List.formPerm (["r54_group", "r56_group"] : List RegName))
      |>.trans (List.formPerm (["r54_lane", "r56_lane"] : List RegName))
      |>.trans (List.formPerm (["r54_left", "r56_left"] : List RegName))
      |>.trans (List.formPerm (["r54_right", "r56_right"] : List RegName))
      |>.trans (List.formPerm (["r54_row", "r56_row"] : List RegName))
      |>.trans (List.formPerm (["r56_z", "r58_z"] : List RegName)),
    (List.formPerm (["vmul_19", "vmul_20"] : List RegionName))⟩

theorem originalScore_source :
    ProgramCorrespondence originalScoreNames
      (original52.surfaceBody ++
      original53.surfaceBody ++
      original54.surfaceBody ++
      original55.surfaceBody ++
      original56.surfaceBody)
      ((Kernels.original.surfaceBody.drop 283).take 24) := by
  prove_register_correspondence

#axiomsClean originalScore_source


def scoreHeadsNames : Renaming :=
  ⟨(List.formPerm (["r49_col", "r51_col"] : List RegName))
      |>.trans (List.formPerm (["r49_group", "r51_group"] : List RegName))
      |>.trans (List.formPerm (["r49_lane", "r51_lane"] : List RegName))
      |>.trans (List.formPerm (["r49_left", "r51_left"] : List RegName))
      |>.trans (List.formPerm (["r49_right", "r51_right"] : List RegName))
      |>.trans (List.formPerm (["r49_row", "r51_row"] : List RegName))
      |>.trans (List.formPerm (["r49_value", "r51_value", "r53_value", "r55_value"] : List RegName))
      |>.trans (List.formPerm (["r50_col", "r52_col"] : List RegName))
      |>.trans (List.formPerm (["r50_group", "r52_group"] : List RegName))
      |>.trans (List.formPerm (["r50_lane", "r52_lane"] : List RegName))
      |>.trans (List.formPerm (["r50_left", "r52_left"] : List RegName))
      |>.trans (List.formPerm (["r50_right", "r52_right"] : List RegName))
      |>.trans (List.formPerm (["r50_row", "r52_row"] : List RegName))
      |>.trans (List.formPerm (["r50_value", "r52_value", "r54_value", "r56_value"] : List RegName))
      |>.trans (List.formPerm (["r51_z", "r53_z", "r55_z"] : List RegName))
      |>.trans (List.formPerm (["r52_z", "r54_z", "r56_z"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21", "candidate_vto_copy_23"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_20", "candidate_vto_copy_22"] : List RegionName))⟩

theorem scoreHeads_source :
    ProgramCorrespondence scoreHeadsNames
      (candidate49.surfaceBody ++
      candidate50.surfaceBody ++
      candidate51.surfaceBody ++
      candidate52.surfaceBody ++
      candidate53.surfaceBody ++
      candidate54.surfaceBody)
      ((Kernels.candidate.surfaceBody.drop 266).take 28) := by
  prove_register_correspondence

#axiomsClean scoreHeads_source


def firstScoreNames : Renaming :=
  ⟨(List.formPerm (["r55_col", "r57_col"] : List RegName))
      |>.trans (List.formPerm (["r55_group", "r57_group"] : List RegName))
      |>.trans (List.formPerm (["r55_lane", "r57_lane"] : List RegName))
      |>.trans (List.formPerm (["r55_left", "r57_left"] : List RegName))
      |>.trans (List.formPerm (["r55_right", "r57_right"] : List RegName))
      |>.trans (List.formPerm (["r55_row", "r57_row"] : List RegName))
      |>.trans (List.formPerm (["r55_value", "r57_value", "r59_value", "r61_value"] : List RegName))
      |>.trans (List.formPerm (["r56_value", "r58_value", "r60_value", "r62_value"] : List RegName))
      |>.trans (List.formPerm (["r56_z", "r58_z", "r60_z", "r62_z"] : List RegName))
      |>.trans (List.formPerm (["r57_z", "r59_z", "r61_z"] : List RegName)),
    (List.formPerm (["candidate_vmul_19", "candidate_vmul_20"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_20", "candidate_vto_copy_22"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_21", "candidate_vto_copy_23"] : List RegionName))⟩

theorem firstScore_source :
    ProgramCorrespondence firstScoreNames
      (candidate55.surfaceBody ++
      candidate56.surfaceBody ++
      candidate57.surfaceBody ++
      candidate58.surfaceBody ++
      candidate59.surfaceBody ++
      candidate60.surfaceBody)
      ((Kernels.candidate.surfaceBody.drop 294).take 26) := by
  prove_register_correspondence

#axiomsClean firstScore_source


def secondHeadDotNames : Renaming :=
  ⟨(List.formPerm (["r64_value", "r68_value"] : List RegName))
      |>.trans (List.formPerm (["r64_z", "r68_z"] : List RegName))
      |>.trans (List.formPerm (["r65_value", "r69_value"] : List RegName))
      |>.trans (List.formPerm (["r65_z", "r69_z"] : List RegName))
      |>.trans (List.formPerm (["r66_col", "r70_col"] : List RegName))
      |>.trans (List.formPerm (["r66_group", "r70_group"] : List RegName))
      |>.trans (List.formPerm (["r66_lane", "r70_lane"] : List RegName))
      |>.trans (List.formPerm (["r66_left", "r70_left"] : List RegName))
      |>.trans (List.formPerm (["r66_right", "r70_right"] : List RegName))
      |>.trans (List.formPerm (["r66_row", "r70_row"] : List RegName))
      |>.trans (List.formPerm (["r66_value", "r70_value"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_23", "candidate_vto_copy_26"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_27"] : List RegionName))⟩

theorem secondHeadDot_source :
    ProgramCorrespondence secondHeadDotNames
      (candidate64.surfaceBody ++
      candidate65.surfaceBody ++
      candidate66.surfaceBody)
      ((Kernels.candidate.surfaceBody.drop 350).take 14) := by
  prove_register_correspondence

#axiomsClean secondHeadDot_source


def secondScoreNames : Renaming :=
  ⟨(List.formPerm (["r67_value", "r71_value", "r75_value"] : List RegName))
      |>.trans (List.formPerm (["r67_z", "r71_z", "r75_z"] : List RegName))
      |>.trans (List.formPerm (["r68_value", "r72_value"] : List RegName))
      |>.trans (List.formPerm (["r68_z", "r72_z"] : List RegName))
      |>.trans (List.formPerm (["r69_value", "r73_value"] : List RegName))
      |>.trans (List.formPerm (["r69_z", "r73_z"] : List RegName))
      |>.trans (List.formPerm (["r70_value", "r74_value"] : List RegName))
      |>.trans (List.formPerm (["r70_z", "r74_z"] : List RegName)),
    (List.formPerm (["candidate_vmul_20", "candidate_vmul_21"] : List RegionName))⟩

theorem secondScore_source :
    ProgramCorrespondence secondScoreNames
      (candidate67.surfaceBody ++
      candidate68.surfaceBody ++
      candidate69.surfaceBody ++
      candidate70.surfaceBody ++
      candidate71.surfaceBody)
      ((Kernels.candidate.surfaceBody.drop 364).take 22) := by
  prove_register_correspondence

#axiomsClean secondScore_source


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ScoreSource
