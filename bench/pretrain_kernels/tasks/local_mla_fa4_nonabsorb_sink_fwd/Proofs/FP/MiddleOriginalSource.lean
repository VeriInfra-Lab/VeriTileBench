import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OriginalSource
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MiddleSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.Structural.RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000
set_option pp.maxSteps 250


/-- The fixed scratch and register names for the checked source slice. -/
def original2Names : Renaming :=
  ⟨(List.formPerm (["r18_col", "r20_col"] : List RegName))
      |>.trans (List.formPerm (["r18_lane", "r20_lane"] : List RegName))
      |>.trans (List.formPerm (["r18_left", "r20_left"] : List RegName))
      |>.trans (List.formPerm (["r18_right", "r20_right"] : List RegName))
      |>.trans (List.formPerm (["r18_row", "r20_row"] : List RegName))
      |>.trans (List.formPerm (["r18_value", "r20_value", "r22_value", "r24_value", "r26_value", "r28_value"] : List RegName))
      |>.trans (List.formPerm (["r19_value", "r21_value", "r23_value", "r25_value", "r27_value", "r29_value"] : List RegName))
      |>.trans (List.formPerm (["r19_z", "r21_z", "r23_z", "r25_z", "r27_z"] : List RegName))
      |>.trans (List.formPerm (["r20_z", "r22_z", "r24_z", "r26_z", "r28_z"] : List RegName))
      |>.trans (List.formPerm (["r21_lane", "r23_lane"] : List RegName))
      |>.trans (List.formPerm (["r27_col", "r29_col"] : List RegName))
      |>.trans (List.formPerm (["r27_lane", "r29_lane"] : List RegName))
      |>.trans (List.formPerm (["r27_left", "r29_left"] : List RegName))
      |>.trans (List.formPerm (["r27_right", "r29_right"] : List RegName))
      |>.trans (List.formPerm (["r27_row", "r29_row"] : List RegName)),
    (List.formPerm (["vmul_7", "vmul_8", "vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_16", "vto_copy_18"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_17", "vto_copy_19"] : List RegionName))⟩

theorem original2_source :
    ProgramCorrespondence original2Names
      (original18.surfaceBody ++
      original19.surfaceBody ++
      original20.surfaceBody ++
      original21.surfaceBody ++
      original22.surfaceBody ++
      original23.surfaceBody ++
      original24.surfaceBody ++
      original25.surfaceBody ++
      original26.surfaceBody ++
      original27.surfaceBody)
      ((Kernels.original.surfaceBody.drop 99).take 57) := by
  prove_register_correspondence

#axiomsClean original2_source


/-- The fixed scratch and register names for the checked source slice. -/
def original3Names : Renaming :=
  ⟨(List.formPerm (["r28_col", "r30_col"] : List RegName))
      |>.trans (List.formPerm (["r28_lane", "r30_lane"] : List RegName))
      |>.trans (List.formPerm (["r28_left", "r30_left"] : List RegName))
      |>.trans (List.formPerm (["r28_right", "r30_right"] : List RegName))
      |>.trans (List.formPerm (["r28_row", "r30_row"] : List RegName))
      |>.trans (List.formPerm (["r28_value", "r30_value", "r32_value", "r34_value", "r36_value", "r38_value"] : List RegName))
      |>.trans (List.formPerm (["r29_value", "r31_value", "r33_value", "r35_value", "r37_value", "r39_value"] : List RegName))
      |>.trans (List.formPerm (["r29_z", "r31_z", "r33_z", "r35_z", "r37_z"] : List RegName))
      |>.trans (List.formPerm (["r30_z", "r32_z", "r34_z", "r36_z", "r38_z"] : List RegName))
      |>.trans (List.formPerm (["r31_lane", "r33_lane"] : List RegName))
      |>.trans (List.formPerm (["r37_col", "r39_col"] : List RegName))
      |>.trans (List.formPerm (["r37_lane", "r39_lane"] : List RegName))
      |>.trans (List.formPerm (["r37_left", "r39_left"] : List RegName))
      |>.trans (List.formPerm (["r37_right", "r39_right"] : List RegName))
      |>.trans (List.formPerm (["r37_row", "r39_row"] : List RegName)),
    (List.formPerm (["vmul_10", "vmul_11", "vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_18", "vto_copy_20"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_19", "vto_copy_21"] : List RegionName))⟩

theorem original3_source :
    ProgramCorrespondence original3Names
      (original28.surfaceBody ++
      original29.surfaceBody ++
      original30.surfaceBody ++
      original31.surfaceBody ++
      original32.surfaceBody ++
      original33.surfaceBody ++
      original34.surfaceBody ++
      original35.surfaceBody ++
      original36.surfaceBody ++
      original37.surfaceBody)
      ((Kernels.original.surfaceBody.drop 156).take 57) := by
  prove_register_correspondence

#axiomsClean original3_source


/-- The fixed scratch and register names for the checked source slice. -/
def original4Names : Renaming :=
  ⟨(List.formPerm (["r38_value", "r40_value", "r42_value", "r44_value", "r46_value", "r48_value", "r50_value", "r52_value"] : List RegName))
      |>.trans (List.formPerm (["r38_z", "r40_z", "r42_z", "r44_z", "r46_z", "r48_z", "r50_z", "r52_z"] : List RegName))
      |>.trans (List.formPerm (["r39_value", "r41_value", "r43_value", "r45_value", "r47_value", "r49_value", "r51_value", "r53_value"] : List RegName))
      |>.trans (List.formPerm (["r39_z", "r41_z", "r43_z", "r45_z", "r47_z", "r49_z", "r51_z", "r53_z"] : List RegName)),
    (List.formPerm (["vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19"] : List RegionName))⟩

theorem original4_source :
    ProgramCorrespondence original4Names
      (original38.surfaceBody ++
      original39.surfaceBody ++
      original40.surfaceBody ++
      original41.surfaceBody ++
      original42.surfaceBody ++
      original43.surfaceBody ++
      original44.surfaceBody ++
      original45.surfaceBody ++
      original46.surfaceBody ++
      original47.surfaceBody ++
      original48.surfaceBody ++
      original49.surfaceBody ++
      original50.surfaceBody ++
      original51.surfaceBody)
      ((Kernels.original.surfaceBody.drop 213).take 70) := by
  prove_register_correspondence

#axiomsClean original4_source

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MiddleSource
