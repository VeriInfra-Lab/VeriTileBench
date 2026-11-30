import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers1 : List (RegName × RegName) :=
  [("r100_lane", "r94_lane"),
   ("r94_lane", "r100_lane"),
   ("r100_value", "r106_value"),
   ("r106_value", "r112_value"),
   ("r112_value", "r118_value"),
   ("r118_value", "r124_value"),
   ("r124_value", "r130_value"),
   ("r130_value", "r136_value"),
   ("r136_value", "r142_value"),
   ("r142_value", "r148_value"),
   ("r148_value", "r154_value"),
   ("r154_value", "r160_value"),
   ("r160_value", "r166_value"),
   ("r166_value", "r172_value"),
   ("r172_value", "r178_value"),
   ("r178_value", "r184_value"),
   ("r184_value", "r190_value"),
   ("r190_value", "r196_value"),
   ("r196_value", "r82_value"),
   ("r82_value", "r88_value"),
   ("r88_value", "r94_value"),
   ("r94_value", "r100_value"),
   ("r100_z", "r106_z"),
   ("r106_z", "r112_z"),
   ("r112_z", "r118_z"),
   ("r118_z", "r124_z"),
   ("r124_z", "r82_z"),
   ("r82_z", "r88_z"),
   ("r88_z", "r94_z"),
   ("r94_z", "r100_z")]

private def registerNames1 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers2 : List (RegName × RegName) :=
  [("r101_col", "r107_col"),
   ("r107_col", "r95_col"),
   ("r95_col", "r101_col"),
   ("r101_group", "r107_group"),
   ("r107_group", "r95_group"),
   ("r95_group", "r101_group"),
   ("r101_lane", "r107_lane"),
   ("r107_lane", "r95_lane"),
   ("r95_lane", "r101_lane"),
   ("r101_left", "r107_left"),
   ("r107_left", "r95_left"),
   ("r95_left", "r101_left"),
   ("r101_right", "r107_right"),
   ("r107_right", "r95_right"),
   ("r95_right", "r101_right"),
   ("r101_row", "r107_row"),
   ("r107_row", "r95_row"),
   ("r95_row", "r101_row")]

private def registerNames2 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers3 : List (RegName × RegName) :=
  [("r101_value", "r107_value"),
   ("r107_value", "r113_value"),
   ("r113_value", "r119_value"),
   ("r119_value", "r125_value"),
   ("r125_value", "r131_value"),
   ("r131_value", "r137_value"),
   ("r137_value", "r143_value"),
   ("r143_value", "r149_value"),
   ("r149_value", "r155_value"),
   ("r155_value", "r161_value"),
   ("r161_value", "r167_value"),
   ("r167_value", "r173_value"),
   ("r173_value", "r179_value"),
   ("r179_value", "r185_value"),
   ("r185_value", "r191_value"),
   ("r191_value", "r197_value"),
   ("r197_value", "r83_value"),
   ("r83_value", "r89_value"),
   ("r89_value", "r95_value"),
   ("r95_value", "r101_value")]

private def registerNames3 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers4 : List (RegName × RegName) :=
  [("r102_value", "r108_value"),
   ("r108_value", "r114_value"),
   ("r114_value", "r120_value"),
   ("r120_value", "r126_value"),
   ("r126_value", "r132_value"),
   ("r132_value", "r138_value"),
   ("r138_value", "r144_value"),
   ("r144_value", "r150_value"),
   ("r150_value", "r156_value"),
   ("r156_value", "r162_value"),
   ("r162_value", "r168_value"),
   ("r168_value", "r174_value"),
   ("r174_value", "r180_value"),
   ("r180_value", "r186_value"),
   ("r186_value", "r192_value"),
   ("r192_value", "r198_value"),
   ("r198_value", "r84_value"),
   ("r84_value", "r90_value"),
   ("r90_value", "r96_value"),
   ("r96_value", "r102_value")]

private def registerNames4 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers5 : List (RegName × RegName) :=
  [("r102_z", "r108_z"),
   ("r108_z", "r114_z"),
   ("r114_z", "r120_z"),
   ("r120_z", "r126_z"),
   ("r126_z", "r132_z"),
   ("r132_z", "r138_z"),
   ("r138_z", "r144_z"),
   ("r144_z", "r150_z"),
   ("r150_z", "r156_z"),
   ("r156_z", "r162_z"),
   ("r162_z", "r168_z"),
   ("r168_z", "r174_z"),
   ("r174_z", "r180_z"),
   ("r180_z", "r186_z"),
   ("r186_z", "r192_z"),
   ("r192_z", "r198_z"),
   ("r198_z", "r84_z"),
   ("r84_z", "r90_z"),
   ("r90_z", "r96_z"),
   ("r96_z", "r102_z")]

private def registerNames5 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers6 : List (RegName × RegName) :=
  [("r103_value", "r109_value"),
   ("r109_value", "r115_value"),
   ("r115_value", "r121_value"),
   ("r121_value", "r127_value"),
   ("r127_value", "r133_value"),
   ("r133_value", "r139_value"),
   ("r139_value", "r145_value"),
   ("r145_value", "r151_value"),
   ("r151_value", "r157_value"),
   ("r157_value", "r163_value"),
   ("r163_value", "r169_value"),
   ("r169_value", "r175_value"),
   ("r175_value", "r181_value"),
   ("r181_value", "r187_value"),
   ("r187_value", "r193_value"),
   ("r193_value", "r85_value"),
   ("r85_value", "r91_value"),
   ("r91_value", "r97_value"),
   ("r97_value", "r103_value"),
   ("r103_z", "r109_z"),
   ("r109_z", "r115_z"),
   ("r115_z", "r121_z"),
   ("r121_z", "r91_z"),
   ("r91_z", "r97_z"),
   ("r97_z", "r103_z"),
   ("r104_col", "r110_col"),
   ("r110_col", "r98_col"),
   ("r98_col", "r104_col"),
   ("r104_group", "r110_group"),
   ("r110_group", "r98_group"),
   ("r98_group", "r104_group")]

private def registerNames6 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers7 : List (RegName × RegName) :=
  [("r104_lane", "r110_lane"),
   ("r110_lane", "r98_lane"),
   ("r98_lane", "r104_lane"),
   ("r104_left", "r110_left"),
   ("r110_left", "r98_left"),
   ("r98_left", "r104_left"),
   ("r104_right", "r110_right"),
   ("r110_right", "r98_right"),
   ("r98_right", "r104_right"),
   ("r104_row", "r110_row"),
   ("r110_row", "r98_row"),
   ("r98_row", "r104_row"),
   ("r104_value", "r110_value"),
   ("r110_value", "r116_value"),
   ("r116_value", "r122_value"),
   ("r122_value", "r128_value"),
   ("r128_value", "r134_value"),
   ("r134_value", "r140_value"),
   ("r140_value", "r146_value"),
   ("r146_value", "r152_value"),
   ("r152_value", "r158_value"),
   ("r158_value", "r164_value"),
   ("r164_value", "r170_value"),
   ("r170_value", "r176_value"),
   ("r176_value", "r182_value"),
   ("r182_value", "r188_value"),
   ("r188_value", "r194_value"),
   ("r194_value", "r80_value"),
   ("r80_value", "r86_value"),
   ("r86_value", "r92_value"),
   ("r92_value", "r98_value"),
   ("r98_value", "r104_value")]

private def registerNames7 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers8 : List (RegName × RegName) :=
  [("r105_value", "r111_value"),
   ("r111_value", "r117_value"),
   ("r117_value", "r123_value"),
   ("r123_value", "r129_value"),
   ("r129_value", "r135_value"),
   ("r135_value", "r141_value"),
   ("r141_value", "r147_value"),
   ("r147_value", "r153_value"),
   ("r153_value", "r159_value"),
   ("r159_value", "r165_value"),
   ("r165_value", "r171_value"),
   ("r171_value", "r177_value"),
   ("r177_value", "r183_value"),
   ("r183_value", "r189_value"),
   ("r189_value", "r195_value"),
   ("r195_value", "r81_value"),
   ("r81_value", "r87_value"),
   ("r87_value", "r93_value"),
   ("r93_value", "r99_value"),
   ("r99_value", "r105_value"),
   ("r105_z", "r111_z"),
   ("r111_z", "r81_z"),
   ("r81_z", "r87_z"),
   ("r87_z", "r93_z"),
   ("r93_z", "r99_z"),
   ("r99_z", "r105_z"),
   ("r107_z", "r113_z"),
   ("r113_z", "r119_z"),
   ("r119_z", "r125_z"),
   ("r125_z", "r131_z"),
   ("r131_z", "r137_z"),
   ("r137_z", "r107_z")]

private def registerNames8 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers9 : List (RegName × RegName) :=
  [("r110_z", "r116_z"),
   ("r116_z", "r122_z"),
   ("r122_z", "r128_z"),
   ("r128_z", "r134_z"),
   ("r134_z", "r140_z"),
   ("r140_z", "r146_z"),
   ("r146_z", "r152_z"),
   ("r152_z", "r158_z"),
   ("r158_z", "r164_z"),
   ("r164_z", "r170_z"),
   ("r170_z", "r176_z"),
   ("r176_z", "r110_z"),
   ("r111_col", "r117_col"),
   ("r117_col", "r111_col"),
   ("r111_group", "r117_group"),
   ("r117_group", "r111_group"),
   ("r111_lane", "r117_lane"),
   ("r117_lane", "r111_lane"),
   ("r111_left", "r117_left"),
   ("r117_left", "r111_left"),
   ("r111_right", "r117_right"),
   ("r117_right", "r111_right"),
   ("r111_row", "r117_row"),
   ("r117_row", "r111_row")]

private def registerNames9 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers10 : List (RegName × RegName) :=
  [("r117_z", "r123_z"),
   ("r123_z", "r129_z"),
   ("r129_z", "r135_z"),
   ("r135_z", "r141_z"),
   ("r141_z", "r147_z"),
   ("r147_z", "r153_z"),
   ("r153_z", "r159_z"),
   ("r159_z", "r165_z"),
   ("r165_z", "r171_z"),
   ("r171_z", "r177_z"),
   ("r177_z", "r183_z"),
   ("r183_z", "r189_z"),
   ("r189_z", "r195_z"),
   ("r195_z", "r117_z"),
   ("r120_lane", "r126_lane"),
   ("r126_lane", "r120_lane"),
   ("r121_col", "r127_col"),
   ("r127_col", "r133_col"),
   ("r133_col", "r121_col"),
   ("r121_group", "r127_group"),
   ("r127_group", "r133_group"),
   ("r133_group", "r121_group"),
   ("r121_lane", "r127_lane"),
   ("r127_lane", "r133_lane"),
   ("r133_lane", "r121_lane"),
   ("r121_left", "r127_left"),
   ("r127_left", "r133_left"),
   ("r133_left", "r121_left"),
   ("r121_right", "r127_right"),
   ("r127_right", "r133_right"),
   ("r133_right", "r121_right")]

private def registerNames10 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers11 : List (RegName × RegName) :=
  [("r121_row", "r127_row"),
   ("r127_row", "r133_row"),
   ("r133_row", "r121_row"),
   ("r124_col", "r130_col"),
   ("r130_col", "r136_col"),
   ("r136_col", "r142_col"),
   ("r142_col", "r124_col"),
   ("r124_group", "r130_group"),
   ("r130_group", "r136_group"),
   ("r136_group", "r142_group"),
   ("r142_group", "r124_group"),
   ("r124_lane", "r130_lane"),
   ("r130_lane", "r136_lane"),
   ("r136_lane", "r142_lane"),
   ("r142_lane", "r124_lane"),
   ("r124_left", "r130_left"),
   ("r130_left", "r136_left"),
   ("r136_left", "r142_left"),
   ("r142_left", "r124_left"),
   ("r124_right", "r130_right"),
   ("r130_right", "r136_right"),
   ("r136_right", "r142_right"),
   ("r142_right", "r124_right"),
   ("r124_row", "r130_row"),
   ("r130_row", "r136_row"),
   ("r136_row", "r142_row"),
   ("r142_row", "r124_row")]

private def registerNames11 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers12 : List (RegName × RegName) :=
  [("r133_z", "r139_z"),
   ("r139_z", "r145_z"),
   ("r145_z", "r151_z"),
   ("r151_z", "r157_z"),
   ("r157_z", "r163_z"),
   ("r163_z", "r169_z"),
   ("r169_z", "r175_z"),
   ("r175_z", "r133_z"),
   ("r135_lane", "r141_lane"),
   ("r141_lane", "r135_lane"),
   ("r137_col", "r143_col"),
   ("r143_col", "r137_col"),
   ("r137_group", "r143_group"),
   ("r143_group", "r137_group"),
   ("r137_lane", "r143_lane"),
   ("r143_lane", "r137_lane"),
   ("r137_left", "r143_left"),
   ("r143_left", "r137_left"),
   ("r137_right", "r143_right"),
   ("r143_right", "r137_right"),
   ("r137_row", "r143_row"),
   ("r143_row", "r137_row"),
   ("r142_z", "r148_z"),
   ("r148_z", "r154_z"),
   ("r154_z", "r160_z"),
   ("r160_z", "r166_z"),
   ("r166_z", "r172_z"),
   ("r172_z", "r178_z"),
   ("r178_z", "r184_z"),
   ("r184_z", "r190_z"),
   ("r190_z", "r196_z"),
   ("r196_z", "r142_z")]

private def registerNames12 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers13 : List (RegName × RegName) :=
  [("r143_z", "r149_z"),
   ("r149_z", "r155_z"),
   ("r155_z", "r161_z"),
   ("r161_z", "r167_z"),
   ("r167_z", "r173_z"),
   ("r173_z", "r179_z"),
   ("r179_z", "r185_z"),
   ("r185_z", "r191_z"),
   ("r191_z", "r143_z"),
   ("r164_lane", "r170_lane"),
   ("r170_lane", "r164_lane"),
   ("r175_col", "r181_col"),
   ("r181_col", "r175_col"),
   ("r175_lane", "r181_lane"),
   ("r181_lane", "r187_lane"),
   ("r187_lane", "r175_lane"),
   ("r175_left", "r181_left"),
   ("r181_left", "r175_left"),
   ("r175_right", "r181_right"),
   ("r181_right", "r175_right"),
   ("r175_row", "r181_row"),
   ("r181_row", "r175_row"),
   ("r176_col", "r182_col"),
   ("r182_col", "r176_col"),
   ("r176_lane", "r182_lane"),
   ("r182_lane", "r176_lane"),
   ("r176_left", "r182_left"),
   ("r182_left", "r176_left"),
   ("r176_right", "r182_right"),
   ("r182_right", "r176_right"),
   ("r176_row", "r182_row"),
   ("r182_row", "r176_row")]

private def registerNames13 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers14 : List (RegName × RegName) :=
  [("r181_z", "r187_z"),
   ("r187_z", "r193_z"),
   ("r193_z", "r181_z"),
   ("r182_z", "r188_z"),
   ("r188_z", "r194_z"),
   ("r194_z", "r182_z"),
   ("r191_col", "r197_col"),
   ("r197_col", "r191_col"),
   ("r191_lane", "r197_lane"),
   ("r197_lane", "r191_lane"),
   ("r191_left", "r197_left"),
   ("r197_left", "r191_left"),
   ("r191_right", "r197_right"),
   ("r197_right", "r191_right"),
   ("r191_row", "r197_row"),
   ("r197_row", "r191_row"),
   ("r80_z", "r86_z"),
   ("r86_z", "r92_z"),
   ("r92_z", "r98_z"),
   ("r98_z", "r80_z"),
   ("r83_z", "r89_z"),
   ("r89_z", "r95_z"),
   ("r95_z", "r83_z"),
   ("r85_col", "r91_col"),
   ("r91_col", "r85_col"),
   ("r85_group", "r91_group"),
   ("r91_group", "r85_group"),
   ("r85_lane", "r91_lane"),
   ("r91_lane", "r85_lane"),
   ("r85_left", "r91_left"),
   ("r91_left", "r85_left")]

private def registerNames14 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers15 : List (RegName × RegName) :=
  [("r85_right", "r91_right"),
   ("r91_right", "r85_right"),
   ("r85_row", "r91_row"),
   ("r91_row", "r85_row")]

private def registerNames15 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registerNames : RegName ≃ RegName :=
  registerNames1.trans (registerNames2.trans (registerNames3.trans (registerNames4.trans (registerNames5.trans (registerNames6.trans (registerNames7.trans (registerNames8.trans (registerNames9.trans (registerNames10.trans (registerNames11.trans (registerNames12.trans (registerNames13.trans (registerNames14.trans (registerNames15))))))))))))))

private def regions1 : List (RegionName × RegionName) :=
  [("candidate_vadd_14", "candidate_vadd_16"),
   ("candidate_vadd_16", "candidate_vadd_18"),
   ("candidate_vadd_18", "candidate_vadd_20"),
   ("candidate_vadd_20", "candidate_vadd_22"),
   ("candidate_vadd_22", "candidate_vadd_24"),
   ("candidate_vadd_24", "candidate_vadd_14"),
   ("candidate_vadd_15", "candidate_vadd_17"),
   ("candidate_vadd_17", "candidate_vadd_19"),
   ("candidate_vadd_19", "candidate_vadd_21"),
   ("candidate_vadd_21", "candidate_vadd_23"),
   ("candidate_vadd_23", "candidate_vadd_25"),
   ("candidate_vadd_25", "candidate_vadd_15"),
   ("candidate_vcat_10", "candidate_vcat_4"),
   ("candidate_vcat_4", "candidate_vcat_6"),
   ("candidate_vcat_6", "candidate_vcat_10"),
   ("candidate_vcat_11", "candidate_vcat_15"),
   ("candidate_vcat_15", "candidate_vcat_7"),
   ("candidate_vcat_7", "candidate_vcat_11"),
   ("candidate_vcat_12", "candidate_vcat_16"),
   ("candidate_vcat_16", "candidate_vcat_8"),
   ("candidate_vcat_8", "candidate_vcat_12")]

private def regionNames1 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions2 : List (RegionName × RegionName) :=
  [("candidate_vcat_13", "candidate_vcat_3"),
   ("candidate_vcat_3", "candidate_vcat_5"),
   ("candidate_vcat_5", "candidate_vcat_9"),
   ("candidate_vcat_9", "candidate_vcat_13"),
   ("candidate_vexp_1", "candidate_vexp_2"),
   ("candidate_vexp_2", "candidate_vexp_1"),
   ("candidate_vmul_23", "candidate_vmul_24"),
   ("candidate_vmul_24", "candidate_vmul_25"),
   ("candidate_vmul_25", "candidate_vmul_26"),
   ("candidate_vmul_26", "candidate_vmul_27"),
   ("candidate_vmul_27", "candidate_vmul_28"),
   ("candidate_vmul_28", "candidate_vmul_30"),
   ("candidate_vmul_30", "candidate_vmul_32"),
   ("candidate_vmul_32", "candidate_vmul_34"),
   ("candidate_vmul_34", "candidate_vmul_37"),
   ("candidate_vmul_37", "candidate_vmul_40"),
   ("candidate_vmul_40", "candidate_vmul_43"),
   ("candidate_vmul_43", "candidate_vmul_46"),
   ("candidate_vmul_46", "candidate_vmul_49"),
   ("candidate_vmul_49", "candidate_vmul_52"),
   ("candidate_vmul_52", "candidate_vmul_55"),
   ("candidate_vmul_55", "candidate_vmul_23")]

private def regionNames2 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions3 : List (RegionName × RegionName) :=
  [("candidate_vmul_29", "candidate_vmul_31"),
   ("candidate_vmul_31", "candidate_vmul_33"),
   ("candidate_vmul_33", "candidate_vmul_36"),
   ("candidate_vmul_36", "candidate_vmul_39"),
   ("candidate_vmul_39", "candidate_vmul_42"),
   ("candidate_vmul_42", "candidate_vmul_45"),
   ("candidate_vmul_45", "candidate_vmul_48"),
   ("candidate_vmul_48", "candidate_vmul_51"),
   ("candidate_vmul_51", "candidate_vmul_54"),
   ("candidate_vmul_54", "candidate_vmul_57"),
   ("candidate_vmul_57", "candidate_vmul_29"),
   ("candidate_vmul_35", "candidate_vmul_38"),
   ("candidate_vmul_38", "candidate_vmul_41"),
   ("candidate_vmul_41", "candidate_vmul_44"),
   ("candidate_vmul_44", "candidate_vmul_47"),
   ("candidate_vmul_47", "candidate_vmul_50"),
   ("candidate_vmul_50", "candidate_vmul_53"),
   ("candidate_vmul_53", "candidate_vmul_56"),
   ("candidate_vmul_56", "candidate_vmul_35"),
   ("candidate_vneg", "candidate_vneg_2"),
   ("candidate_vneg_2", "candidate_vneg"),
   ("candidate_vneg_1", "candidate_vneg_3"),
   ("candidate_vneg_3", "candidate_vneg_1")]

private def regionNames3 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions4 : List (RegionName × RegionName) :=
  [("candidate_vsub_10", "candidate_vsub_11"),
   ("candidate_vsub_11", "candidate_vsub_12"),
   ("candidate_vsub_12", "candidate_vsub_9"),
   ("candidate_vsub_9", "candidate_vsub_10"),
   ("candidate_vsum_2", "candidate_vsum_3"),
   ("candidate_vsum_3", "candidate_vsum_5"),
   ("candidate_vsum_5", "candidate_vsum_7"),
   ("candidate_vsum_7", "candidate_vsum_2"),
   ("candidate_vsum_4", "candidate_vsum_6"),
   ("candidate_vsum_6", "candidate_vsum_4"),
   ("candidate_vto_copy_16", "candidate_vto_copy_18"),
   ("candidate_vto_copy_18", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_16"),
   ("candidate_vto_copy_36", "candidate_vto_copy_42"),
   ("candidate_vto_copy_42", "candidate_vto_copy_48"),
   ("candidate_vto_copy_48", "candidate_vto_copy_55"),
   ("candidate_vto_copy_55", "candidate_vto_copy_64"),
   ("candidate_vto_copy_64", "candidate_vto_copy_36"),
   ("candidate_vto_copy_37", "candidate_vto_copy_43"),
   ("candidate_vto_copy_43", "candidate_vto_copy_49"),
   ("candidate_vto_copy_49", "candidate_vto_copy_56"),
   ("candidate_vto_copy_56", "candidate_vto_copy_37")]

private def regionNames4 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions5 : List (RegionName × RegionName) :=
  [("candidate_vto_copy_38", "candidate_vto_copy_44"),
   ("candidate_vto_copy_44", "candidate_vto_copy_51"),
   ("candidate_vto_copy_51", "candidate_vto_copy_58"),
   ("candidate_vto_copy_58", "candidate_vto_copy_38"),
   ("candidate_vto_copy_39", "candidate_vto_copy_45"),
   ("candidate_vto_copy_45", "candidate_vto_copy_52"),
   ("candidate_vto_copy_52", "candidate_vto_copy_61"),
   ("candidate_vto_copy_61", "candidate_vto_copy_39"),
   ("candidate_vto_copy_40", "candidate_vto_copy_46"),
   ("candidate_vto_copy_46", "candidate_vto_copy_53"),
   ("candidate_vto_copy_53", "candidate_vto_copy_62"),
   ("candidate_vto_copy_62", "candidate_vto_copy_40"),
   ("candidate_vto_copy_41", "candidate_vto_copy_47"),
   ("candidate_vto_copy_47", "candidate_vto_copy_54"),
   ("candidate_vto_copy_54", "candidate_vto_copy_63"),
   ("candidate_vto_copy_63", "candidate_vto_copy_41"),
   ("candidate_vto_copy_50", "candidate_vto_copy_57"),
   ("candidate_vto_copy_57", "candidate_vto_copy_50")]

private def regionNames5 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regionNames : RegionName ≃ RegionName :=
  regionNames1.trans (regionNames2.trans (regionNames3.trans (regionNames4.trans (regionNames5))))

def names : Renaming :=
  ⟨registerNames, regionNames⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

attribute [local irreducible] relabel in
theorem transfer (M : Algebra Word) (a b : List ComputeStmt) (s t : State Word)
    (binding : ProgramCorrespondence names a b)
    (caps : Transfers M former (sourceBounds names limits) a)
    (old : Trace M former a (relabel names.symm s) t) :
    Trace M limits b s (relabel names t) :=
  binding.transfer_trace M limits s t old.ran
    (trace M former (sourceBounds names limits) a caps _ old.safe)

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource
