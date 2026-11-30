import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.CandidateSource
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
def candidate2Names : Renaming :=
  ⟨(List.formPerm (["r16_col", "r18_col"] : List RegName))
      |>.trans (List.formPerm (["r16_lane", "r18_lane"] : List RegName))
      |>.trans (List.formPerm (["r16_left", "r18_left"] : List RegName))
      |>.trans (List.formPerm (["r16_right", "r18_right"] : List RegName))
      |>.trans (List.formPerm (["r16_row", "r18_row"] : List RegName))
      |>.trans (List.formPerm (["r16_value", "r18_value", "r20_value", "r22_value", "r24_value", "r26_value"] : List RegName))
      |>.trans (List.formPerm (["r17_value", "r19_value", "r21_value", "r23_value", "r25_value", "r27_value"] : List RegName))
      |>.trans (List.formPerm (["r17_z", "r19_z", "r21_z", "r23_z", "r25_z"] : List RegName))
      |>.trans (List.formPerm (["r18_z", "r20_z", "r22_z", "r24_z", "r26_z"] : List RegName))
      |>.trans (List.formPerm (["r19_lane", "r21_lane"] : List RegName))
      |>.trans (List.formPerm (["r25_col", "r27_col"] : List RegName))
      |>.trans (List.formPerm (["r25_lane", "r27_lane"] : List RegName))
      |>.trans (List.formPerm (["r25_left", "r27_left"] : List RegName))
      |>.trans (List.formPerm (["r25_right", "r27_right"] : List RegName))
      |>.trans (List.formPerm (["r25_row", "r27_row"] : List RegName)),
    (List.formPerm (["candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_16", "candidate_vto_copy_18"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_17", "candidate_vto_copy_19"] : List RegionName))⟩

theorem candidate2_source :
    ProgramCorrespondence candidate2Names
      (candidate16.surfaceBody ++
      candidate17.surfaceBody ++
      candidate18.surfaceBody ++
      candidate19.surfaceBody ++
      candidate20.surfaceBody ++
      candidate21.surfaceBody ++
      candidate22.surfaceBody ++
      candidate23.surfaceBody ++
      candidate24.surfaceBody ++
      candidate25.surfaceBody)
      ((Kernels.candidate.surfaceBody.drop 90).take 57) := by
  prove_register_correspondence

#axiomsClean candidate2_source


/-- The fixed scratch and register names for the checked source slice. -/
def candidate3Names : Renaming :=
  ⟨(List.formPerm (["r26_col", "r28_col"] : List RegName))
      |>.trans (List.formPerm (["r26_lane", "r28_lane"] : List RegName))
      |>.trans (List.formPerm (["r26_left", "r28_left"] : List RegName))
      |>.trans (List.formPerm (["r26_right", "r28_right"] : List RegName))
      |>.trans (List.formPerm (["r26_row", "r28_row"] : List RegName))
      |>.trans (List.formPerm (["r26_value", "r28_value", "r30_value", "r32_value", "r34_value", "r36_value"] : List RegName))
      |>.trans (List.formPerm (["r27_value", "r29_value", "r31_value", "r33_value", "r35_value"] : List RegName))
      |>.trans (List.formPerm (["r27_z", "r29_z", "r31_z", "r33_z", "r35_z"] : List RegName))
      |>.trans (List.formPerm (["r28_z", "r30_z", "r32_z", "r34_z", "r36_z"] : List RegName))
      |>.trans (List.formPerm (["r29_lane", "r31_lane"] : List RegName)),
    (List.formPerm (["candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_18", "candidate_vto_copy_20"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_19", "candidate_vto_copy_21"] : List RegionName))⟩

theorem candidate3_source :
    ProgramCorrespondence candidate3Names
      (candidate26.surfaceBody ++
      candidate27.surfaceBody ++
      candidate28.surfaceBody ++
      candidate29.surfaceBody ++
      candidate30.surfaceBody ++
      candidate31.surfaceBody ++
      candidate32.surfaceBody ++
      candidate33.surfaceBody ++
      candidate34.surfaceBody)
      ((Kernels.candidate.surfaceBody.drop 147).take 49) := by
  prove_register_correspondence

#axiomsClean candidate3_source


/-- The fixed scratch and register names for the checked source slice. -/
def candidate4Names : Renaming :=
  ⟨(List.formPerm (["r35_value", "r37_value", "r39_value", "r41_value", "r43_value", "r45_value", "r47_value", "r49_value"] : List RegName))
      |>.trans (List.formPerm (["r35_z", "r37_z", "r39_z", "r41_z", "r43_z", "r45_z", "r47_z", "r49_z"] : List RegName))
      |>.trans (List.formPerm (["r36_value", "r38_value", "r40_value", "r42_value", "r44_value", "r46_value", "r48_value", "r50_value"] : List RegName))
      |>.trans (List.formPerm (["r36_z", "r38_z", "r40_z", "r42_z", "r44_z", "r46_z", "r48_z", "r50_z"] : List RegName)),
    (List.formPerm (["candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19"] : List RegionName))
      |>.trans (Equiv.swap "candidate_vto_copy_19" "candidate_vto_copy_21")⟩

theorem candidate4_source :
    ProgramCorrespondence candidate4Names
      (candidate35.surfaceBody ++
      candidate36.surfaceBody ++
      candidate37.surfaceBody ++
      candidate38.surfaceBody ++
      candidate39.surfaceBody ++
      candidate40.surfaceBody ++
      candidate41.surfaceBody ++
      candidate42.surfaceBody ++
      candidate43.surfaceBody ++
      candidate44.surfaceBody ++
      candidate45.surfaceBody ++
      candidate46.surfaceBody ++
      candidate47.surfaceBody ++
      candidate48.surfaceBody)
      ((Kernels.candidate.surfaceBody.drop 196).take 70) := by
  prove_register_correspondence

#axiomsClean candidate4_source


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.MiddleSource
