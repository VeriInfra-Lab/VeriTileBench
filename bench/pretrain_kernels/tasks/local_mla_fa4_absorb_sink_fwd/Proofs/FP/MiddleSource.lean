import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.MiddleSource
open VeriTile Triton FP.Structural RegisterRenaming
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000


private theorem append_correspondence {names : Renaming}
    {a b c d : List ComputeStmt} (left : ProgramCorrespondence names a b)
    (right : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction left with
  | empty => exact right
  | cons step tail ih => exact .cons step ih


private abbrev originalDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
def originalNames : Renaming :=
  ⟨(List.formPerm (["r16_value", "r18_value", "r20_value", "r22_value", "r24_value", "r26_value", "r28_value", "r30_value", "r32_value", "r34_value", "r36_value", "r38_value", "r40_value", "r42_value", "r44_value", "r46_value", "r48_value", "r50_value", "r52_value"] : List RegName))
      |>.trans (List.formPerm (["r16_z", "r18_z"] : List RegName))
      |>.trans (List.formPerm (["r17_value", "r19_value", "r21_value", "r23_value", "r25_value", "r27_value", "r29_value", "r31_value", "r33_value", "r35_value", "r37_value", "r39_value", "r41_value", "r43_value", "r45_value", "r47_value", "r49_value", "r51_value", "r53_value"] : List RegName))
      |>.trans (List.formPerm (["r17_z", "r19_z", "r21_z", "r23_z", "r25_z", "r27_z"] : List RegName))
      |>.trans (List.formPerm (["r18_col", "r20_col"] : List RegName))
      |>.trans (List.formPerm (["r18_lane", "r20_lane"] : List RegName))
      |>.trans (List.formPerm (["r18_left", "r20_left"] : List RegName))
      |>.trans (List.formPerm (["r18_right", "r20_right"] : List RegName))
      |>.trans (List.formPerm (["r18_row", "r20_row"] : List RegName))
      |>.trans (List.formPerm (["r20_z", "r22_z", "r24_z", "r26_z", "r28_z"] : List RegName))
      |>.trans (List.formPerm (["r21_lane", "r23_lane"] : List RegName))
      |>.trans (List.formPerm (["r27_col", "r29_col"] : List RegName))
      |>.trans (List.formPerm (["r27_lane", "r29_lane"] : List RegName))
      |>.trans (List.formPerm (["r27_left", "r29_left"] : List RegName))
      |>.trans (List.formPerm (["r27_right", "r29_right"] : List RegName))
      |>.trans (List.formPerm (["r27_row", "r29_row"] : List RegName))
      |>.trans (List.formPerm (["r28_col", "r30_col"] : List RegName))
      |>.trans (List.formPerm (["r28_lane", "r30_lane"] : List RegName))
      |>.trans (List.formPerm (["r28_left", "r30_left"] : List RegName))
      |>.trans (List.formPerm (["r28_right", "r30_right"] : List RegName))
      |>.trans (List.formPerm (["r28_row", "r30_row"] : List RegName))
      |>.trans (List.formPerm (["r29_z", "r31_z", "r33_z", "r35_z", "r37_z"] : List RegName))
      |>.trans (List.formPerm (["r30_z", "r32_z", "r34_z", "r36_z", "r38_z", "r40_z", "r42_z", "r44_z", "r46_z", "r48_z", "r50_z", "r52_z"] : List RegName))
      |>.trans (List.formPerm (["r31_lane", "r33_lane"] : List RegName))
      |>.trans (List.formPerm (["r37_col", "r39_col"] : List RegName))
      |>.trans (List.formPerm (["r37_lane", "r39_lane"] : List RegName))
      |>.trans (List.formPerm (["r37_left", "r39_left"] : List RegName))
      |>.trans (List.formPerm (["r37_right", "r39_right"] : List RegName))
      |>.trans (List.formPerm (["r37_row", "r39_row"] : List RegName))
      |>.trans (List.formPerm (["r39_z", "r41_z", "r43_z", "r45_z", "r47_z", "r49_z", "r51_z", "r53_z"] : List RegName)),
    (List.formPerm (["vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_7", "vmul_8", "vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_16", "vto_copy_18", "vto_copy_20"] : List RegionName))
      |>.trans (List.formPerm (["vto_copy_17", "vto_copy_19", "vto_copy_21"] : List RegionName))⟩


private theorem originalBlock1 : ProgramCorrespondence originalNames ((originalDonor.drop 80).take 38) ((Kernels.original.surfaceBody.drop 90).take 38) := by
  prove_register_correspondence
#axiomsClean originalBlock1


private theorem originalBlock2 : ProgramCorrespondence originalNames ((originalDonor.drop 118).take 41) ((Kernels.original.surfaceBody.drop 128).take 41) := by
  prove_register_correspondence
#axiomsClean originalBlock2


private theorem originalBlock3 : ProgramCorrespondence originalNames ((originalDonor.drop 159).take 36) ((Kernels.original.surfaceBody.drop 169).take 36) := by
  prove_register_correspondence
#axiomsClean originalBlock3


private theorem originalBlock4 : ProgramCorrespondence originalNames ((originalDonor.drop 195).take 38) ((Kernels.original.surfaceBody.drop 205).take 38) := by
  prove_register_correspondence
#axiomsClean originalBlock4


private theorem originalBlock5 : ProgramCorrespondence originalNames ((originalDonor.drop 233).take 40) ((Kernels.original.surfaceBody.drop 243).take 40) := by
  prove_register_correspondence
#axiomsClean originalBlock5


private theorem originalDonorSlices :
    ((originalDonor.drop 80).take 38) ++ (((originalDonor.drop 118).take 41) ++ (((originalDonor.drop 159).take 36) ++ (((originalDonor.drop 195).take 38) ++ (((originalDonor.drop 233).take 40))))) = ((originalDonor.drop 80).take 193) := rfl

private theorem originalTargetSlices :
    ((Kernels.original.surfaceBody.drop 90).take 38) ++ (((Kernels.original.surfaceBody.drop 128).take 41) ++ (((Kernels.original.surfaceBody.drop 169).take 36) ++ (((Kernels.original.surfaceBody.drop 205).take 38) ++ (((Kernels.original.surfaceBody.drop 243).take 40))))) = ((Kernels.original.surfaceBody.drop 90).take 193) := rfl

theorem original_source :
    ProgramCorrespondence originalNames ((originalDonor.drop 80).take 193)
      ((Kernels.original.surfaceBody.drop 90).take 193) := by
  rw [← originalDonorSlices, ← originalTargetSlices]
  exact append_correspondence originalBlock1 (append_correspondence originalBlock2 (append_correspondence originalBlock3 (append_correspondence originalBlock4 (originalBlock5))))
#axiomsClean original_source


private abbrev candidateDonor := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
def candidateNames : Renaming :=
  ⟨(List.formPerm (["r16_col", "r18_col"] : List RegName))
      |>.trans (List.formPerm (["r16_lane", "r18_lane"] : List RegName))
      |>.trans (List.formPerm (["r16_left", "r18_left"] : List RegName))
      |>.trans (List.formPerm (["r16_right", "r18_right"] : List RegName))
      |>.trans (List.formPerm (["r16_row", "r18_row"] : List RegName))
      |>.trans (List.formPerm (["r16_value", "r18_value", "r20_value", "r22_value", "r24_value", "r26_value", "r28_value", "r30_value", "r32_value", "r34_value", "r36_value", "r38_value", "r40_value", "r42_value", "r44_value", "r46_value", "r48_value", "r50_value", "r52_value", "r54_value", "r56_value", "r58_value", "r60_value", "r62_value"] : List RegName))
      |>.trans (List.formPerm (["r17_value", "r19_value", "r21_value", "r23_value", "r25_value", "r27_value", "r29_value", "r31_value", "r33_value", "r35_value", "r37_value", "r39_value", "r41_value", "r43_value", "r45_value", "r47_value", "r49_value", "r51_value", "r53_value", "r55_value", "r57_value", "r59_value", "r61_value", "r63_value"] : List RegName))
      |>.trans (List.formPerm (["r17_z", "r19_z", "r21_z", "r23_z", "r25_z"] : List RegName))
      |>.trans (List.formPerm (["r18_z", "r20_z", "r22_z", "r24_z", "r26_z"] : List RegName))
      |>.trans (List.formPerm (["r19_lane", "r21_lane"] : List RegName))
      |>.trans (List.formPerm (["r25_col", "r27_col"] : List RegName))
      |>.trans (List.formPerm (["r25_lane", "r27_lane"] : List RegName))
      |>.trans (List.formPerm (["r25_left", "r27_left"] : List RegName))
      |>.trans (List.formPerm (["r25_right", "r27_right"] : List RegName))
      |>.trans (List.formPerm (["r25_row", "r27_row"] : List RegName))
      |>.trans (List.formPerm (["r26_col", "r28_col"] : List RegName))
      |>.trans (List.formPerm (["r26_lane", "r28_lane"] : List RegName))
      |>.trans (List.formPerm (["r26_left", "r28_left"] : List RegName))
      |>.trans (List.formPerm (["r26_right", "r28_right"] : List RegName))
      |>.trans (List.formPerm (["r26_row", "r28_row"] : List RegName))
      |>.trans (List.formPerm (["r27_z", "r29_z", "r31_z", "r33_z", "r35_z", "r37_z", "r39_z", "r41_z", "r43_z", "r45_z", "r47_z", "r49_z"] : List RegName))
      |>.trans (List.formPerm (["r28_z", "r30_z", "r32_z", "r34_z", "r36_z", "r38_z", "r40_z", "r42_z", "r44_z", "r46_z", "r48_z", "r50_z", "r52_z"] : List RegName))
      |>.trans (List.formPerm (["r29_lane", "r31_lane"] : List RegName))
      |>.trans (List.formPerm (["r49_col", "r51_col"] : List RegName))
      |>.trans (List.formPerm (["r49_group", "r51_group"] : List RegName))
      |>.trans (List.formPerm (["r49_lane", "r51_lane"] : List RegName))
      |>.trans (List.formPerm (["r49_left", "r51_left"] : List RegName))
      |>.trans (List.formPerm (["r49_right", "r51_right"] : List RegName))
      |>.trans (List.formPerm (["r49_row", "r51_row"] : List RegName))
      |>.trans (List.formPerm (["r51_z", "r53_z", "r55_z"] : List RegName))
      |>.trans (List.formPerm (["r52_col", "r54_col"] : List RegName))
      |>.trans (List.formPerm (["r52_group", "r54_group"] : List RegName))
      |>.trans (List.formPerm (["r52_lane", "r54_lane"] : List RegName))
      |>.trans (List.formPerm (["r52_left", "r54_left"] : List RegName))
      |>.trans (List.formPerm (["r52_right", "r54_right"] : List RegName))
      |>.trans (List.formPerm (["r52_row", "r54_row"] : List RegName))
      |>.trans (List.formPerm (["r54_z", "r56_z", "r58_z", "r60_z", "r62_z"] : List RegName))
      |>.trans (List.formPerm (["r55_col", "r57_col"] : List RegName))
      |>.trans (List.formPerm (["r55_lane", "r57_lane"] : List RegName))
      |>.trans (List.formPerm (["r55_left", "r57_left"] : List RegName))
      |>.trans (List.formPerm (["r55_right", "r57_right"] : List RegName))
      |>.trans (List.formPerm (["r55_row", "r57_row"] : List RegName))
      |>.trans (List.formPerm (["r57_z", "r59_z", "r61_z", "r63_z"] : List RegName)),
    (List.formPerm (["candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_20", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_16", "candidate_vto_copy_18", "candidate_vto_copy_20", "candidate_vto_copy_22", "candidate_vto_copy_24"] : List RegionName))
      |>.trans (List.formPerm (["candidate_vto_copy_17", "candidate_vto_copy_19", "candidate_vto_copy_21", "candidate_vto_copy_23", "candidate_vto_copy_25"] : List RegionName))⟩


private theorem candidateBlock1 : ProgramCorrespondence candidateNames ((candidateDonor.drop 80).take 39) ((Kernels.candidate.surfaceBody.drop 90).take 39) := by
  prove_register_correspondence
#axiomsClean candidateBlock1


private theorem candidateBlock2 : ProgramCorrespondence candidateNames ((candidateDonor.drop 119).take 42) ((Kernels.candidate.surfaceBody.drop 129).take 42) := by
  prove_register_correspondence
#axiomsClean candidateBlock2


private theorem candidateBlock3 : ProgramCorrespondence candidateNames ((candidateDonor.drop 161).take 40) ((Kernels.candidate.surfaceBody.drop 171).take 40) := by
  prove_register_correspondence
#axiomsClean candidateBlock3


private theorem candidateBlock4 : ProgramCorrespondence candidateNames ((candidateDonor.drop 201).take 40) ((Kernels.candidate.surfaceBody.drop 211).take 40) := by
  prove_register_correspondence
#axiomsClean candidateBlock4


private theorem candidateBlock5 : ProgramCorrespondence candidateNames ((candidateDonor.drop 241).take 38) ((Kernels.candidate.surfaceBody.drop 251).take 38) := by
  prove_register_correspondence
#axiomsClean candidateBlock5


private theorem candidateBlock6 : ProgramCorrespondence candidateNames ((candidateDonor.drop 279).take 40) ((Kernels.candidate.surfaceBody.drop 289).take 40) := by
  prove_register_correspondence
#axiomsClean candidateBlock6


private theorem candidateDonorSlices :
    ((candidateDonor.drop 80).take 39) ++ (((candidateDonor.drop 119).take 42) ++ (((candidateDonor.drop 161).take 40) ++ (((candidateDonor.drop 201).take 40) ++ (((candidateDonor.drop 241).take 38) ++ (((candidateDonor.drop 279).take 40)))))) = ((candidateDonor.drop 80).take 239) := rfl

private theorem candidateTargetSlices :
    ((Kernels.candidate.surfaceBody.drop 90).take 39) ++ (((Kernels.candidate.surfaceBody.drop 129).take 42) ++ (((Kernels.candidate.surfaceBody.drop 171).take 40) ++ (((Kernels.candidate.surfaceBody.drop 211).take 40) ++ (((Kernels.candidate.surfaceBody.drop 251).take 38) ++ (((Kernels.candidate.surfaceBody.drop 289).take 40)))))) = ((Kernels.candidate.surfaceBody.drop 90).take 239) := rfl

theorem candidate_source :
    ProgramCorrespondence candidateNames ((candidateDonor.drop 80).take 239)
      ((Kernels.candidate.surfaceBody.drop 90).take 239) := by
  rw [← candidateDonorSlices, ← candidateTargetSlices]
  exact append_correspondence candidateBlock1 (append_correspondence candidateBlock2 (append_correspondence candidateBlock3 (append_correspondence candidateBlock4 (append_correspondence candidateBlock5 (candidateBlock6)))))
#axiomsClean candidate_source


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.MiddleSource
