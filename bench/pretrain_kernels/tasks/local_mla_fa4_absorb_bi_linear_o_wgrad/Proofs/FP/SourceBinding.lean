import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.SourceBinding

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 23000000

private theorem append_correspondence {names : Renaming}
    {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b)
    (remaining : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact remaining
  | cons statement tail ih => exact .cons statement ih

def originalNames : Renaming :=
  ⟨(List.formPerm (["r16_z", "r14_z", "r13_z", "r12_z",
        "r11_z", "r10_z", "r9_z", "r8_z"] : List RegName))
      |>.trans (List.formPerm (["r18_col", "r16_col"] : List RegName))
      |>.trans (List.formPerm (["r18_lane", "r16_lane"] : List RegName))
      |>.trans (List.formPerm (["r18_left", "r16_left"] : List RegName))
      |>.trans (List.formPerm (["r18_right", "r16_right"] : List RegName))
      |>.trans (List.formPerm (["r18_row", "r16_row"] : List RegName))
      |>.trans (List.formPerm (["r21_lane", "r19_lane"] : List RegName))
      |>.trans (List.formPerm (["r25_z", "r23_z", "r21_z", "r19_z",
        "r17_z", "r15_z"] : List RegName))
      |>.trans (List.formPerm (["r26_z", "r24_z", "r22_z", "r20_z",
        "r18_z"] : List RegName))
      |>.trans (List.formPerm (["r27_col", "r25_col"] : List RegName))
      |>.trans (List.formPerm (["r27_lane", "r25_lane"] : List RegName))
      |>.trans (List.formPerm (["r27_left", "r25_left"] : List RegName))
      |>.trans (List.formPerm (["r27_right", "r25_right"] : List RegName))
      |>.trans (List.formPerm (["r27_row", "r25_row"] : List RegName))
      |>.trans (List.formPerm (["r28_col", "r26_col"] : List RegName))
      |>.trans (List.formPerm (["r28_lane", "r26_lane"] : List RegName))
      |>.trans (List.formPerm (["r28_left", "r26_left"] : List RegName))
      |>.trans (List.formPerm (["r28_right", "r26_right"] : List RegName))
      |>.trans (List.formPerm (["r28_row", "r26_row"] : List RegName))
      |>.trans (List.formPerm (["r31_lane", "r29_lane"] : List RegName))
      |>.trans (List.formPerm (["r35_z", "r33_z", "r31_z", "r29_z",
        "r27_z"] : List RegName))
      |>.trans (List.formPerm (["r37_col", "r35_col"] : List RegName))
      |>.trans (List.formPerm (["r37_lane", "r35_lane"] : List RegName))
      |>.trans (List.formPerm (["r37_left", "r35_left"] : List RegName))
      |>.trans (List.formPerm (["r37_right", "r35_right"] : List RegName))
      |>.trans (List.formPerm (["r37_row", "r35_row"] : List RegName))
      |>.trans (List.formPerm (["r52_z", "r50_z", "r48_z", "r46_z",
        "r44_z", "r42_z", "r40_z", "r38_z",
        "r36_z", "r34_z", "r32_z", "r30_z",
        "r28_z"] : List RegName))
      |>.trans (List.formPerm (["r54_col", "r52_col"] : List RegName))
      |>.trans (List.formPerm (["r54_group", "r52_group"] : List RegName))
      |>.trans (List.formPerm (["r54_lane", "r52_lane"] : List RegName))
      |>.trans (List.formPerm (["r54_left", "r52_left"] : List RegName))
      |>.trans (List.formPerm (["r54_right", "r52_right"] : List RegName))
      |>.trans (List.formPerm (["r54_row", "r52_row"] : List RegName))
      |>.trans (List.formPerm (["r58_maximum", "r56_maximum"] : List RegName))
      |>.trans (List.formPerm (["r58_row_values", "r56_row_values"] : List RegName))
      |>.trans (List.formPerm (["r58_total", "r56_total"] : List RegName))
      |>.trans (List.formPerm (["r58_weights", "r56_weights"] : List RegName))
      |>.trans (List.formPerm (["r58_z", "r56_z", "r54_z"] : List RegName))
      |>.trans (List.formPerm (["r59_value", "r57_value", "r55_value", "r53_value",
        "r51_value", "r49_value", "r47_value", "r45_value",
        "r43_value", "r41_value", "r39_value", "r37_value",
        "r35_value", "r33_value", "r31_value", "r29_value",
        "r27_value", "r25_value", "r23_value", "r21_value",
        "r19_value", "r17_value", "r15_value"] : List RegName))
      |>.trans (List.formPerm (["r59_z", "r57_z", "r55_z", "r53_z",
        "r51_z", "r49_z", "r47_z", "r45_z",
        "r43_z", "r41_z", "r39_z", "r37_z"] : List RegName))
      |>.trans (List.formPerm (["r60_col", "r58_col"] : List RegName))
      |>.trans (List.formPerm (["r60_group", "r58_group"] : List RegName))
      |>.trans (List.formPerm (["r60_lane", "r58_lane", "r56_lane"] : List RegName))
      |>.trans (List.formPerm (["r60_left", "r58_left"] : List RegName))
      |>.trans (List.formPerm (["r60_right", "r58_right"] : List RegName))
      |>.trans (List.formPerm (["r60_row", "r58_row"] : List RegName))
      |>.trans (List.formPerm (["r60_value", "r58_value", "r56_value", "r54_value",
        "r52_value", "r50_value", "r48_value", "r46_value",
        "r44_value", "r42_value", "r40_value", "r38_value",
        "r36_value", "r34_value", "r32_value", "r30_value",
        "r28_value", "r26_value", "r24_value", "r22_value",
        "r20_value", "r18_value", "r16_value", "r14_value",
        "r13_value", "r12_value", "r11_value", "r10_value",
        "r9_value", "r8_value"] : List RegName)),
    (List.formPerm (["vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19",
        "vto_copy_20", "vto_copy_21", "vto_copy_22"] : List RegionName))⟩

private theorem originalBlock1 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 0).take 40)
      ((Kernels.original.surfaceBody.drop 0).take 40) := by
  prove_register_correspondence

#axiomsClean originalBlock1

private theorem originalBlock2 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 45).take 30)
      ((Kernels.original.surfaceBody.drop 40).take 30) := by
  prove_register_correspondence

#axiomsClean originalBlock2

private theorem originalBlock3 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 80).take 38)
      ((Kernels.original.surfaceBody.drop 70).take 38) := by
  prove_register_correspondence

#axiomsClean originalBlock3

private theorem originalBlock4 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 118).take 41)
      ((Kernels.original.surfaceBody.drop 108).take 41) := by
  prove_register_correspondence

#axiomsClean originalBlock4

private theorem originalBlock5 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 159).take 36)
      ((Kernels.original.surfaceBody.drop 149).take 36) := by
  prove_register_correspondence

#axiomsClean originalBlock5

private theorem originalBlock6 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 195).take 38)
      ((Kernels.original.surfaceBody.drop 185).take 38) := by
  prove_register_correspondence

#axiomsClean originalBlock6

private theorem originalBlock7 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 233).take 40)
      ((Kernels.original.surfaceBody.drop 223).take 40) := by
  prove_register_correspondence

#axiomsClean originalBlock7

private theorem originalBlock8 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 273).take 40)
      ((Kernels.original.surfaceBody.drop 263).take 40) := by
  prove_reduction_correspondence

#axiomsClean originalBlock8

private theorem originalBlock9 :
    ProgramCorrespondence originalNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 313).take 9)
      ((Kernels.original.surfaceBody.drop 303).take 9) := by
  prove_register_correspondence

#axiomsClean originalBlock9

def originalForwardPrefix : List ComputeStmt :=
  ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 0).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 45).take 30) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 80).take 38) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 118).take 41) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 159).take 36) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 195).take 38) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 233).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 273).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 313).take 9)))))))))

private theorem originalPartition :
    ((Kernels.original.surfaceBody.drop 0).take 40) ++ (
    ((Kernels.original.surfaceBody.drop 40).take 30) ++ (
    ((Kernels.original.surfaceBody.drop 70).take 38) ++ (
    ((Kernels.original.surfaceBody.drop 108).take 41) ++ (
    ((Kernels.original.surfaceBody.drop 149).take 36) ++ (
    ((Kernels.original.surfaceBody.drop 185).take 38) ++ (
    ((Kernels.original.surfaceBody.drop 223).take 40) ++ (
    ((Kernels.original.surfaceBody.drop 263).take 40) ++ (
    ((Kernels.original.surfaceBody.drop 303).take 9))))))))) = Kernels.original.surfaceBody.take 312 := rfl

theorem originalPrefix : ProgramCorrespondence originalNames originalForwardPrefix
    (Kernels.original.surfaceBody.take 312) := by
  rw [← originalPartition]
  exact append_correspondence originalBlock1 (
    append_correspondence originalBlock2 (
    append_correspondence originalBlock3 (
    append_correspondence originalBlock4 (
    append_correspondence originalBlock5 (
    append_correspondence originalBlock6 (
    append_correspondence originalBlock7 (
    append_correspondence originalBlock8 (
    originalBlock9))))))))

#axiomsClean originalPrefix

def candidateNames : Renaming :=
  ⟨(List.formPerm (["r14_z", "r13_z", "r12_z", "r11_z",
        "r10_z", "r9_z", "r8_z"] : List RegName))
      |>.trans (List.formPerm (["r16_col", "r14_col"] : List RegName))
      |>.trans (List.formPerm (["r16_lane", "r14_lane"] : List RegName))
      |>.trans (List.formPerm (["r16_left", "r14_left"] : List RegName))
      |>.trans (List.formPerm (["r16_right", "r14_right"] : List RegName))
      |>.trans (List.formPerm (["r16_row", "r14_row"] : List RegName))
      |>.trans (List.formPerm (["r19_lane", "r17_lane"] : List RegName))
      |>.trans (List.formPerm (["r23_z", "r21_z", "r19_z", "r17_z",
        "r15_z"] : List RegName))
      |>.trans (List.formPerm (["r24_z", "r22_z", "r20_z", "r18_z",
        "r16_z"] : List RegName))
      |>.trans (List.formPerm (["r25_col", "r23_col"] : List RegName))
      |>.trans (List.formPerm (["r25_lane", "r23_lane"] : List RegName))
      |>.trans (List.formPerm (["r25_left", "r23_left"] : List RegName))
      |>.trans (List.formPerm (["r25_right", "r23_right"] : List RegName))
      |>.trans (List.formPerm (["r25_row", "r23_row"] : List RegName))
      |>.trans (List.formPerm (["r26_col", "r24_col"] : List RegName))
      |>.trans (List.formPerm (["r26_lane", "r24_lane"] : List RegName))
      |>.trans (List.formPerm (["r26_left", "r24_left"] : List RegName))
      |>.trans (List.formPerm (["r26_right", "r24_right"] : List RegName))
      |>.trans (List.formPerm (["r26_row", "r24_row"] : List RegName))
      |>.trans (List.formPerm (["r29_lane", "r27_lane"] : List RegName))
      |>.trans (List.formPerm (["r47_z", "r45_z", "r43_z", "r41_z",
        "r39_z", "r37_z", "r35_z", "r33_z",
        "r31_z", "r29_z", "r27_z", "r25_z"] : List RegName))
      |>.trans (List.formPerm (["r49_col", "r47_col"] : List RegName))
      |>.trans (List.formPerm (["r49_group", "r47_group"] : List RegName))
      |>.trans (List.formPerm (["r49_lane", "r47_lane"] : List RegName))
      |>.trans (List.formPerm (["r49_left", "r47_left"] : List RegName))
      |>.trans (List.formPerm (["r49_right", "r47_right"] : List RegName))
      |>.trans (List.formPerm (["r49_row", "r47_row"] : List RegName))
      |>.trans (List.formPerm (["r50_z", "r48_z", "r46_z", "r44_z",
        "r42_z", "r40_z", "r38_z", "r36_z",
        "r34_z", "r32_z", "r30_z", "r28_z",
        "r26_z"] : List RegName))
      |>.trans (List.formPerm (["r52_col", "r50_col"] : List RegName))
      |>.trans (List.formPerm (["r52_group", "r50_group"] : List RegName))
      |>.trans (List.formPerm (["r52_lane", "r50_lane"] : List RegName))
      |>.trans (List.formPerm (["r52_left", "r50_left"] : List RegName))
      |>.trans (List.formPerm (["r52_right", "r50_right"] : List RegName))
      |>.trans (List.formPerm (["r52_row", "r50_row"] : List RegName))
      |>.trans (List.formPerm (["r53_z", "r51_z", "r49_z"] : List RegName))
      |>.trans (List.formPerm (["r55_col", "r53_col"] : List RegName))
      |>.trans (List.formPerm (["r55_lane", "r53_lane"] : List RegName))
      |>.trans (List.formPerm (["r55_left", "r53_left"] : List RegName))
      |>.trans (List.formPerm (["r55_right", "r53_right"] : List RegName))
      |>.trans (List.formPerm (["r55_row", "r53_row"] : List RegName))
      |>.trans (List.formPerm (["r62_maximum", "r60_maximum"] : List RegName))
      |>.trans (List.formPerm (["r62_row_values", "r60_row_values"] : List RegName))
      |>.trans (List.formPerm (["r62_total", "r60_total"] : List RegName))
      |>.trans (List.formPerm (["r62_weights", "r60_weights"] : List RegName))
      |>.trans (List.formPerm (["r62_z", "r60_z", "r58_z", "r56_z",
        "r54_z", "r52_z"] : List RegName))
      |>.trans (List.formPerm (["r64_col", "r62_col"] : List RegName))
      |>.trans (List.formPerm (["r64_lane", "r62_lane", "r60_lane"] : List RegName))
      |>.trans (List.formPerm (["r64_left", "r62_left"] : List RegName))
      |>.trans (List.formPerm (["r64_right", "r62_right"] : List RegName))
      |>.trans (List.formPerm (["r64_row", "r62_row"] : List RegName))
      |>.trans (List.formPerm (["r65_z", "r63_z", "r61_z", "r59_z",
        "r57_z", "r55_z"] : List RegName))
      |>.trans (List.formPerm (["r67_col", "r65_col"] : List RegName))
      |>.trans (List.formPerm (["r67_group", "r65_group"] : List RegName))
      |>.trans (List.formPerm (["r67_lane", "r65_lane"] : List RegName))
      |>.trans (List.formPerm (["r67_left", "r65_left"] : List RegName))
      |>.trans (List.formPerm (["r67_right", "r65_right"] : List RegName))
      |>.trans (List.formPerm (["r67_row", "r65_row"] : List RegName))
      |>.trans (List.formPerm (["r68_z", "r66_z", "r64_z"] : List RegName))
      |>.trans (List.formPerm (["r70_col", "r68_col"] : List RegName))
      |>.trans (List.formPerm (["r70_lane", "r68_lane"] : List RegName))
      |>.trans (List.formPerm (["r70_left", "r68_left"] : List RegName))
      |>.trans (List.formPerm (["r70_right", "r68_right"] : List RegName))
      |>.trans (List.formPerm (["r70_row", "r68_row"] : List RegName))
      |>.trans (List.formPerm (["r77_maximum", "r75_maximum"] : List RegName))
      |>.trans (List.formPerm (["r77_row_values", "r75_row_values"] : List RegName))
      |>.trans (List.formPerm (["r77_total", "r75_total"] : List RegName))
      |>.trans (List.formPerm (["r77_weights", "r75_weights"] : List RegName))
      |>.trans (List.formPerm (["r77_z", "r75_z", "r73_z", "r71_z",
        "r69_z", "r67_z"] : List RegName))
      |>.trans (List.formPerm (["r80_value", "r78_value", "r76_value", "r74_value",
        "r72_value", "r70_value", "r68_value", "r66_value",
        "r64_value", "r62_value", "r60_value", "r58_value",
        "r56_value", "r54_value", "r52_value", "r50_value",
        "r48_value", "r46_value", "r44_value", "r42_value",
        "r40_value", "r38_value", "r36_value", "r34_value",
        "r32_value", "r30_value", "r28_value", "r26_value",
        "r24_value", "r22_value", "r20_value", "r18_value",
        "r16_value", "r14_value", "r13_value", "r12_value",
        "r11_value", "r10_value", "r9_value", "r8_value"] : List RegName))
      |>.trans (List.formPerm (["r80_z", "r78_z", "r76_z", "r74_z",
        "r72_z", "r70_z"] : List RegName))
      |>.trans (List.formPerm (["r81_col", "r79_col", "r77_col"] : List RegName))
      |>.trans (List.formPerm (["r81_group", "r79_group"] : List RegName))
      |>.trans (List.formPerm (["r81_lane", "r79_lane", "r77_lane", "r75_lane"] : List RegName))
      |>.trans (List.formPerm (["r81_left", "r79_left", "r77_left"] : List RegName))
      |>.trans (List.formPerm (["r81_right", "r79_right", "r77_right"] : List RegName))
      |>.trans (List.formPerm (["r81_row", "r79_row", "r77_row"] : List RegName))
      |>.trans (List.formPerm (["r81_value", "r79_value", "r77_value", "r75_value",
        "r73_value", "r71_value", "r69_value", "r67_value",
        "r65_value", "r63_value", "r61_value", "r59_value",
        "r57_value", "r55_value", "r53_value", "r51_value",
        "r49_value", "r47_value", "r45_value", "r43_value",
        "r41_value", "r39_value", "r37_value", "r35_value",
        "r33_value", "r31_value", "r29_value", "r27_value",
        "r25_value", "r23_value", "r21_value", "r19_value",
        "r17_value", "r15_value"] : List RegName)),
    (List.formPerm (["candidate_vto_copy_16", "candidate_vto_copy_17", "candidate_vto_copy_18", "candidate_vto_copy_19",
        "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23",
        "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27",
        "candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_30"] : List RegionName))⟩

private theorem candidateBlock1 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 0).take 40)
      ((Kernels.candidate.surfaceBody.drop 0).take 40) := by
  prove_register_correspondence

#axiomsClean candidateBlock1

private theorem candidateBlock2 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 45).take 30)
      ((Kernels.candidate.surfaceBody.drop 40).take 30) := by
  prove_register_correspondence

#axiomsClean candidateBlock2

private theorem candidateBlock3 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 80).take 39)
      ((Kernels.candidate.surfaceBody.drop 70).take 39) := by
  prove_register_correspondence

#axiomsClean candidateBlock3

private theorem candidateBlock4 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 119).take 42)
      ((Kernels.candidate.surfaceBody.drop 109).take 42) := by
  prove_register_correspondence

#axiomsClean candidateBlock4

private theorem candidateBlock5 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 161).take 40)
      ((Kernels.candidate.surfaceBody.drop 151).take 40) := by
  prove_register_correspondence

#axiomsClean candidateBlock5

private theorem candidateBlock6 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 201).take 40)
      ((Kernels.candidate.surfaceBody.drop 191).take 40) := by
  prove_register_correspondence

#axiomsClean candidateBlock6

private theorem candidateBlock7 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 241).take 38)
      ((Kernels.candidate.surfaceBody.drop 231).take 38) := by
  prove_register_correspondence

#axiomsClean candidateBlock7

private theorem candidateBlock8 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 279).take 40)
      ((Kernels.candidate.surfaceBody.drop 269).take 40) := by
  prove_register_correspondence

#axiomsClean candidateBlock8

private theorem candidateBlock9 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 319).take 38)
      ((Kernels.candidate.surfaceBody.drop 309).take 38) := by
  prove_reduction_correspondence

#axiomsClean candidateBlock9

private theorem candidateBlock10 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 357).take 40)
      ((Kernels.candidate.surfaceBody.drop 347).take 40) := by
  prove_register_correspondence

#axiomsClean candidateBlock10

private theorem candidateBlock11 :
    ProgramCorrespondence candidateNames
      ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 397).take 38)
      ((Kernels.candidate.surfaceBody.drop 387).take 38) := by
  prove_reduction_correspondence

#axiomsClean candidateBlock11

def candidateForwardPrefix : List ComputeStmt :=
  ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 0).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 45).take 30) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 80).take 39) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 119).take 42) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 161).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 201).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 241).take 38) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 279).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 319).take 38) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 357).take 40) ++ (
    ((VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.drop 397).take 38)))))))))))

private theorem candidatePartition :
    ((Kernels.candidate.surfaceBody.drop 0).take 40) ++ (
    ((Kernels.candidate.surfaceBody.drop 40).take 30) ++ (
    ((Kernels.candidate.surfaceBody.drop 70).take 39) ++ (
    ((Kernels.candidate.surfaceBody.drop 109).take 42) ++ (
    ((Kernels.candidate.surfaceBody.drop 151).take 40) ++ (
    ((Kernels.candidate.surfaceBody.drop 191).take 40) ++ (
    ((Kernels.candidate.surfaceBody.drop 231).take 38) ++ (
    ((Kernels.candidate.surfaceBody.drop 269).take 40) ++ (
    ((Kernels.candidate.surfaceBody.drop 309).take 38) ++ (
    ((Kernels.candidate.surfaceBody.drop 347).take 40) ++ (
    ((Kernels.candidate.surfaceBody.drop 387).take 38))))))))))) = Kernels.candidate.surfaceBody.take 425 := rfl

theorem candidatePrefix : ProgramCorrespondence candidateNames candidateForwardPrefix
    (Kernels.candidate.surfaceBody.take 425) := by
  rw [← candidatePartition]
  exact append_correspondence candidateBlock1 (
    append_correspondence candidateBlock2 (
    append_correspondence candidateBlock3 (
    append_correspondence candidateBlock4 (
    append_correspondence candidateBlock5 (
    append_correspondence candidateBlock6 (
    append_correspondence candidateBlock7 (
    append_correspondence candidateBlock8 (
    append_correspondence candidateBlock9 (
    append_correspondence candidateBlock10 (
    candidateBlock11))))))))))

#axiomsClean candidatePrefix

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.SourceBinding
