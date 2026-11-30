import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateAdjointSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r100_lane" : RegName), ("r102_lane" : RegName)],
   [("r100_maximum" : RegName), ("r102_maximum" : RegName)],
   [("r100_row_values" : RegName), ("r102_row_values" : RegName)],
   [("r100_total" : RegName), ("r102_total" : RegName)],
   [("r100_value" : RegName), ("r98_value" : RegName), ("r96_value" : RegName), ("r94_value" : RegName), ("r92_value" : RegName), ("r90_value" : RegName), ("r88_value" : RegName), ("r86_value" : RegName), ("r84_value" : RegName), ("r82_value" : RegName), ("r80_value" : RegName), ("r78_value" : RegName), ("r76_value" : RegName), ("r74_value" : RegName), ("r72_value" : RegName), ("r70_value" : RegName), ("r68_value" : RegName), ("r66_value" : RegName), ("r184_value" : RegName), ("r182_value" : RegName), ("r180_value" : RegName), ("r178_value" : RegName), ("r176_value" : RegName), ("r174_value" : RegName), ("r172_value" : RegName), ("r170_value" : RegName), ("r168_value" : RegName), ("r166_value" : RegName), ("r164_value" : RegName), ("r162_value" : RegName), ("r160_value" : RegName), ("r158_value" : RegName), ("r156_value" : RegName), ("r154_value" : RegName), ("r152_value" : RegName), ("r150_value" : RegName), ("r148_value" : RegName), ("r146_value" : RegName), ("r144_value" : RegName), ("r142_value" : RegName), ("r140_value" : RegName), ("r138_value" : RegName), ("r136_value" : RegName), ("r134_value" : RegName), ("r132_value" : RegName), ("r130_value" : RegName), ("r128_value" : RegName), ("r126_value" : RegName), ("r124_value" : RegName), ("r122_value" : RegName), ("r120_value" : RegName), ("r118_value" : RegName), ("r116_value" : RegName), ("r114_value" : RegName), ("r112_value" : RegName), ("r110_value" : RegName), ("r108_value" : RegName), ("r106_value" : RegName), ("r104_value" : RegName), ("r102_value" : RegName)],
   [("r100_weights" : RegName), ("r102_weights" : RegName)],
   [("r100_z" : RegName), ("r98_z" : RegName), ("r96_z" : RegName), ("r94_z" : RegName), ("r92_z" : RegName), ("r90_z" : RegName), ("r88_z" : RegName), ("r86_z" : RegName), ("r84_z" : RegName), ("r82_z" : RegName), ("r80_z" : RegName), ("r78_z" : RegName), ("r76_z" : RegName), ("r74_z" : RegName), ("r72_z" : RegName), ("r70_z" : RegName), ("r68_z" : RegName), ("r66_z" : RegName), ("r108_z" : RegName), ("r106_z" : RegName), ("r104_z" : RegName), ("r102_z" : RegName)],
   [("r101_col" : RegName), ("r99_col" : RegName)],
   [("r101_group" : RegName), ("r99_group" : RegName)],
   [("r101_lane" : RegName), ("r99_lane" : RegName), ("r97_lane" : RegName)],
   [("r101_left" : RegName), ("r99_left" : RegName)],
   [("r101_right" : RegName), ("r99_right" : RegName)],
   [("r101_row" : RegName), ("r99_row" : RegName)],
   [("r101_value" : RegName), ("r99_value" : RegName), ("r97_value" : RegName), ("r95_value" : RegName), ("r93_value" : RegName), ("r91_value" : RegName), ("r89_value" : RegName), ("r87_value" : RegName), ("r85_value" : RegName), ("r83_value" : RegName), ("r81_value" : RegName), ("r79_value" : RegName), ("r77_value" : RegName), ("r75_value" : RegName), ("r73_value" : RegName), ("r71_value" : RegName), ("r69_value" : RegName), ("r67_value" : RegName), ("r65_value" : RegName), ("r185_value" : RegName), ("r183_value" : RegName), ("r181_value" : RegName), ("r179_value" : RegName), ("r177_value" : RegName), ("r175_value" : RegName), ("r173_value" : RegName), ("r171_value" : RegName), ("r169_value" : RegName), ("r167_value" : RegName), ("r165_value" : RegName), ("r163_value" : RegName), ("r161_value" : RegName), ("r159_value" : RegName), ("r157_value" : RegName), ("r155_value" : RegName), ("r153_value" : RegName), ("r151_value" : RegName), ("r149_value" : RegName), ("r147_value" : RegName), ("r145_value" : RegName), ("r143_value" : RegName), ("r141_value" : RegName), ("r139_value" : RegName), ("r137_value" : RegName), ("r135_value" : RegName), ("r133_value" : RegName), ("r131_value" : RegName), ("r129_value" : RegName), ("r127_value" : RegName), ("r125_value" : RegName), ("r123_value" : RegName), ("r121_value" : RegName), ("r119_value" : RegName), ("r117_value" : RegName), ("r115_value" : RegName), ("r113_value" : RegName), ("r111_value" : RegName), ("r109_value" : RegName), ("r107_value" : RegName), ("r105_value" : RegName), ("r103_value" : RegName)],
   [("r101_z" : RegName), ("r121_z" : RegName), ("r119_z" : RegName), ("r117_z" : RegName), ("r115_z" : RegName), ("r113_z" : RegName), ("r111_z" : RegName), ("r109_z" : RegName), ("r107_z" : RegName), ("r105_z" : RegName), ("r103_z" : RegName)],
   [("r108_col" : RegName), ("r110_col" : RegName)],
   [("r108_group" : RegName), ("r110_group" : RegName)],
   [("r108_lane" : RegName), ("r110_lane" : RegName)],
   [("r108_left" : RegName), ("r110_left" : RegName)],
   [("r108_right" : RegName), ("r110_right" : RegName)],
   [("r108_row" : RegName), ("r110_row" : RegName)],
   [("r110_z" : RegName), ("r118_z" : RegName), ("r116_z" : RegName), ("r114_z" : RegName), ("r112_z" : RegName)],
   [("r117_lane" : RegName), ("r119_lane" : RegName)],
   [("r118_col" : RegName), ("r120_col" : RegName)],
   [("r118_group" : RegName), ("r120_group" : RegName)],
   [("r118_lane" : RegName), ("r120_lane" : RegName)],
   [("r118_left" : RegName), ("r120_left" : RegName)],
   [("r118_right" : RegName), ("r120_right" : RegName)],
   [("r118_row" : RegName), ("r120_row" : RegName)],
   [("r120_z" : RegName), ("r124_z" : RegName), ("r122_z" : RegName)],
   [("r121_col" : RegName), ("r123_col" : RegName)],
   [("r121_group" : RegName), ("r123_group" : RegName)],
   [("r121_lane" : RegName), ("r123_lane" : RegName)],
   [("r121_left" : RegName), ("r123_left" : RegName)],
   [("r121_right" : RegName), ("r123_right" : RegName)],
   [("r121_row" : RegName), ("r123_row" : RegName)],
   [("r123_z" : RegName), ("r127_z" : RegName), ("r125_z" : RegName)],
   [("r124_col" : RegName), ("r126_col" : RegName)],
   [("r124_group" : RegName), ("r126_group" : RegName)],
   [("r124_lane" : RegName), ("r126_lane" : RegName)],
   [("r124_left" : RegName), ("r126_left" : RegName)],
   [("r124_right" : RegName), ("r126_right" : RegName)],
   [("r124_row" : RegName), ("r126_row" : RegName)],
   [("r126_z" : RegName), ("r134_z" : RegName), ("r132_z" : RegName), ("r130_z" : RegName), ("r128_z" : RegName)],
   [("r127_col" : RegName), ("r129_col" : RegName)],
   [("r127_group" : RegName), ("r129_group" : RegName)],
   [("r127_lane" : RegName), ("r129_lane" : RegName)],
   [("r127_left" : RegName), ("r129_left" : RegName)],
   [("r127_right" : RegName), ("r129_right" : RegName)],
   [("r127_row" : RegName), ("r129_row" : RegName)],
   [("r129_z" : RegName), ("r147_z" : RegName), ("r145_z" : RegName), ("r143_z" : RegName), ("r141_z" : RegName), ("r139_z" : RegName), ("r137_z" : RegName), ("r135_z" : RegName), ("r133_z" : RegName), ("r131_z" : RegName)],
   [("r134_col" : RegName), ("r136_col" : RegName)],
   [("r134_group" : RegName), ("r136_group" : RegName)],
   [("r134_lane" : RegName), ("r136_lane" : RegName)],
   [("r134_left" : RegName), ("r136_left" : RegName)],
   [("r134_right" : RegName), ("r136_right" : RegName)],
   [("r134_row" : RegName), ("r136_row" : RegName)],
   [("r136_z" : RegName), ("r144_z" : RegName), ("r142_z" : RegName), ("r140_z" : RegName), ("r138_z" : RegName)],
   [("r143_lane" : RegName), ("r145_lane" : RegName)],
   [("r144_col" : RegName), ("r146_col" : RegName)],
   [("r144_group" : RegName), ("r146_group" : RegName)],
   [("r144_lane" : RegName), ("r146_lane" : RegName)],
   [("r144_left" : RegName), ("r146_left" : RegName)],
   [("r144_right" : RegName), ("r146_right" : RegName)],
   [("r144_row" : RegName), ("r146_row" : RegName)],
   [("r146_z" : RegName), ("r150_z" : RegName), ("r148_z" : RegName)],
   [("r147_col" : RegName), ("r149_col" : RegName)],
   [("r147_group" : RegName), ("r149_group" : RegName)],
   [("r147_lane" : RegName), ("r149_lane" : RegName)],
   [("r147_left" : RegName), ("r149_left" : RegName)],
   [("r147_right" : RegName), ("r149_right" : RegName)],
   [("r147_row" : RegName), ("r149_row" : RegName)],
   [("r149_z" : RegName), ("r153_z" : RegName), ("r151_z" : RegName)],
   [("r150_col" : RegName), ("r152_col" : RegName)],
   [("r150_group" : RegName), ("r152_group" : RegName)],
   [("r150_lane" : RegName), ("r152_lane" : RegName)],
   [("r150_left" : RegName), ("r152_left" : RegName)],
   [("r150_right" : RegName), ("r152_right" : RegName)],
   [("r150_row" : RegName), ("r152_row" : RegName)],
   [("r152_z" : RegName), ("r160_z" : RegName), ("r158_z" : RegName), ("r156_z" : RegName), ("r154_z" : RegName)],
   [("r153_col" : RegName), ("r155_col" : RegName)],
   [("r153_group" : RegName), ("r155_group" : RegName)],
   [("r153_lane" : RegName), ("r155_lane" : RegName)],
   [("r153_left" : RegName), ("r155_left" : RegName)],
   [("r153_right" : RegName), ("r155_right" : RegName)],
   [("r153_row" : RegName), ("r155_row" : RegName)],
   [("r155_z" : RegName), ("r173_z" : RegName), ("r171_z" : RegName), ("r169_z" : RegName), ("r167_z" : RegName), ("r165_z" : RegName), ("r163_z" : RegName), ("r161_z" : RegName), ("r159_z" : RegName), ("r157_z" : RegName)],
   [("r160_col" : RegName), ("r162_col" : RegName)],
   [("r160_group" : RegName), ("r162_group" : RegName)],
   [("r160_lane" : RegName), ("r162_lane" : RegName)],
   [("r160_left" : RegName), ("r162_left" : RegName)],
   [("r160_right" : RegName), ("r162_right" : RegName)],
   [("r160_row" : RegName), ("r162_row" : RegName)],
   [("r162_z" : RegName), ("r170_z" : RegName), ("r168_z" : RegName), ("r166_z" : RegName), ("r164_z" : RegName)],
   [("r169_lane" : RegName), ("r171_lane" : RegName)],
   [("r170_col" : RegName), ("r172_col" : RegName)],
   [("r170_group" : RegName), ("r172_group" : RegName)],
   [("r170_lane" : RegName), ("r172_lane" : RegName)],
   [("r170_left" : RegName), ("r172_left" : RegName)],
   [("r170_right" : RegName), ("r172_right" : RegName)],
   [("r170_row" : RegName), ("r172_row" : RegName)],
   [("r172_z" : RegName), ("r176_z" : RegName), ("r174_z" : RegName)],
   [("r173_col" : RegName), ("r175_col" : RegName)],
   [("r173_group" : RegName), ("r175_group" : RegName)],
   [("r173_lane" : RegName), ("r175_lane" : RegName)],
   [("r173_left" : RegName), ("r175_left" : RegName)],
   [("r173_right" : RegName), ("r175_right" : RegName)],
   [("r173_row" : RegName), ("r175_row" : RegName)],
   [("r175_z" : RegName), ("r179_z" : RegName), ("r177_z" : RegName)],
   [("r176_col" : RegName), ("r178_col" : RegName)],
   [("r176_group" : RegName), ("r178_group" : RegName)],
   [("r176_lane" : RegName), ("r178_lane" : RegName)],
   [("r176_left" : RegName), ("r178_left" : RegName)],
   [("r176_right" : RegName), ("r178_right" : RegName)],
   [("r176_row" : RegName), ("r178_row" : RegName)],
   [("r178_z" : RegName), ("r184_z" : RegName), ("r182_z" : RegName), ("r180_z" : RegName)],
   [("r179_col" : RegName), ("r181_col" : RegName)],
   [("r179_group" : RegName), ("r181_group" : RegName)],
   [("r179_lane" : RegName), ("r181_lane" : RegName)],
   [("r179_left" : RegName), ("r181_left" : RegName)],
   [("r179_right" : RegName), ("r181_right" : RegName)],
   [("r179_row" : RegName), ("r181_row" : RegName)],
   [("r181_z" : RegName), ("r185_z" : RegName), ("r183_z" : RegName)],
   [("r65_z" : RegName), ("r67_z" : RegName)],
   [("r67_col" : RegName), ("r69_col" : RegName)],
   [("r67_group" : RegName), ("r69_group" : RegName)],
   [("r67_lane" : RegName), ("r69_lane" : RegName)],
   [("r67_left" : RegName), ("r69_left" : RegName)],
   [("r67_right" : RegName), ("r69_right" : RegName)],
   [("r67_row" : RegName), ("r69_row" : RegName)],
   [("r69_z" : RegName), ("r75_z" : RegName), ("r73_z" : RegName), ("r71_z" : RegName)],
   [("r73_lane" : RegName), ("r77_lane" : RegName), ("r75_lane" : RegName)],
   [("r73_maximum" : RegName), ("r75_maximum" : RegName)],
   [("r73_row_values" : RegName), ("r75_row_values" : RegName)],
   [("r73_total" : RegName), ("r75_total" : RegName)],
   [("r73_weights" : RegName), ("r75_weights" : RegName)],
   [("r75_col" : RegName), ("r77_col" : RegName)],
   [("r75_group" : RegName), ("r77_group" : RegName)],
   [("r75_left" : RegName), ("r77_left" : RegName)],
   [("r75_right" : RegName), ("r77_right" : RegName)],
   [("r75_row" : RegName), ("r77_row" : RegName)],
   [("r76_lane" : RegName), ("r78_lane" : RegName)],
   [("r76_maximum" : RegName), ("r78_maximum" : RegName)],
   [("r76_row_values" : RegName), ("r78_row_values" : RegName)],
   [("r76_total" : RegName), ("r78_total" : RegName)],
   [("r76_weights" : RegName), ("r78_weights" : RegName)],
   [("r77_z" : RegName), ("r79_z" : RegName)],
   [("r79_col" : RegName), ("r81_col" : RegName)],
   [("r79_group" : RegName), ("r81_group" : RegName)],
   [("r79_lane" : RegName), ("r81_lane" : RegName)],
   [("r79_left" : RegName), ("r81_left" : RegName)],
   [("r79_right" : RegName), ("r81_right" : RegName)],
   [("r79_row" : RegName), ("r81_row" : RegName)],
   [("r81_z" : RegName), ("r87_z" : RegName), ("r85_z" : RegName), ("r83_z" : RegName)],
   [("r85_lane" : RegName), ("r89_lane" : RegName), ("r87_lane" : RegName)],
   [("r85_maximum" : RegName), ("r87_maximum" : RegName)],
   [("r85_row_values" : RegName), ("r87_row_values" : RegName)],
   [("r85_total" : RegName), ("r87_total" : RegName)],
   [("r85_weights" : RegName), ("r87_weights" : RegName)],
   [("r87_col" : RegName), ("r89_col" : RegName)],
   [("r87_group" : RegName), ("r89_group" : RegName)],
   [("r87_left" : RegName), ("r89_left" : RegName)],
   [("r87_right" : RegName), ("r89_right" : RegName)],
   [("r87_row" : RegName), ("r89_row" : RegName)],
   [("r88_lane" : RegName), ("r90_lane" : RegName)],
   [("r88_maximum" : RegName), ("r90_maximum" : RegName)],
   [("r88_row_values" : RegName), ("r90_row_values" : RegName)],
   [("r88_total" : RegName), ("r90_total" : RegName)],
   [("r88_weights" : RegName), ("r90_weights" : RegName)],
   [("r89_z" : RegName), ("r91_z" : RegName)],
   [("r91_col" : RegName), ("r93_col" : RegName)],
   [("r91_group" : RegName), ("r93_group" : RegName)],
   [("r91_lane" : RegName), ("r93_lane" : RegName)],
   [("r91_left" : RegName), ("r93_left" : RegName)],
   [("r91_right" : RegName), ("r93_right" : RegName)],
   [("r91_row" : RegName), ("r93_row" : RegName)],
   [("r93_z" : RegName), ("r99_z" : RegName), ("r97_z" : RegName), ("r95_z" : RegName)],
   [("r97_maximum" : RegName), ("r99_maximum" : RegName)],
   [("r97_row_values" : RegName), ("r99_row_values" : RegName)],
   [("r97_total" : RegName), ("r99_total" : RegName)],
   [("r97_weights" : RegName), ("r99_weights" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_12" : RegionName), ("candidate_vadd_13" : RegionName), ("candidate_vadd_14" : RegionName), ("candidate_vadd_15" : RegionName), ("candidate_vadd_16" : RegionName), ("candidate_vadd_17" : RegionName), ("candidate_vadd_18" : RegionName)],
   [("candidate_vbmm_10" : RegionName), ("candidate_vbmm_12" : RegionName), ("candidate_vbmm_14" : RegionName), ("candidate_vbmm_16" : RegionName), ("candidate_vbmm_18" : RegionName), ("candidate_vbmm_20" : RegionName), ("candidate_vbmm_22" : RegionName), ("candidate_vbmm_24" : RegionName), ("candidate_vbmm_26" : RegionName), ("candidate_vbmm_28" : RegionName), ("candidate_vbmm_6" : RegionName), ("candidate_vbmm_8" : RegionName)],
   [("candidate_vbmm_11" : RegionName), ("candidate_vbmm_13" : RegionName), ("candidate_vbmm_15" : RegionName), ("candidate_vbmm_17" : RegionName), ("candidate_vbmm_19" : RegionName), ("candidate_vbmm_21" : RegionName), ("candidate_vbmm_23" : RegionName), ("candidate_vbmm_25" : RegionName), ("candidate_vbmm_27" : RegionName), ("candidate_vbmm_29" : RegionName), ("candidate_vbmm_7" : RegionName), ("candidate_vbmm_9" : RegionName)],
   [("candidate_vcat_10" : RegionName), ("candidate_vcat_11" : RegionName), ("candidate_vcat_12" : RegionName), ("candidate_vcat_13" : RegionName), ("candidate_vcat_14" : RegionName), ("candidate_vcat_7" : RegionName), ("candidate_vcat_8" : RegionName), ("candidate_vcat_9" : RegionName)],
   [("candidate_vmul_24" : RegionName), ("candidate_vmul_26" : RegionName), ("candidate_vmul_28" : RegionName), ("candidate_vmul_30" : RegionName), ("candidate_vmul_32" : RegionName), ("candidate_vmul_34" : RegionName), ("candidate_vmul_36" : RegionName), ("candidate_vmul_38" : RegionName), ("candidate_vmul_40" : RegionName), ("candidate_vmul_42" : RegionName)],
   [("candidate_vmul_25" : RegionName), ("candidate_vmul_27" : RegionName), ("candidate_vmul_29" : RegionName), ("candidate_vmul_31" : RegionName), ("candidate_vmul_33" : RegionName), ("candidate_vmul_35" : RegionName), ("candidate_vmul_37" : RegionName), ("candidate_vmul_39" : RegionName), ("candidate_vmul_41" : RegionName), ("candidate_vmul_43" : RegionName)],
   [("candidate_vsub_10" : RegionName), ("candidate_vsub_8" : RegionName), ("candidate_vsub_20" : RegionName), ("candidate_vsub_18" : RegionName), ("candidate_vsub_16" : RegionName), ("candidate_vsub_14" : RegionName), ("candidate_vsub_12" : RegionName)],
   [("candidate_vsub_11" : RegionName), ("candidate_vsub_9" : RegionName), ("candidate_vsub_7" : RegionName), ("candidate_vsub_19" : RegionName), ("candidate_vsub_17" : RegionName), ("candidate_vsub_15" : RegionName), ("candidate_vsub_13" : RegionName)],
   [("candidate_vto_copy_37" : RegionName), ("candidate_vto_copy_43" : RegionName), ("candidate_vto_copy_49" : RegionName), ("candidate_vto_copy_55" : RegionName), ("candidate_vto_copy_61" : RegionName), ("candidate_vto_copy_67" : RegionName), ("candidate_vto_copy_73" : RegionName)],
   [("candidate_vto_copy_38" : RegionName), ("candidate_vto_copy_44" : RegionName), ("candidate_vto_copy_50" : RegionName), ("candidate_vto_copy_56" : RegionName), ("candidate_vto_copy_62" : RegionName), ("candidate_vto_copy_68" : RegionName), ("candidate_vto_copy_74" : RegionName)],
   [("candidate_vto_copy_39" : RegionName), ("candidate_vto_copy_45" : RegionName), ("candidate_vto_copy_51" : RegionName), ("candidate_vto_copy_57" : RegionName), ("candidate_vto_copy_63" : RegionName), ("candidate_vto_copy_69" : RegionName), ("candidate_vto_copy_75" : RegionName)],
   [("candidate_vto_copy_40" : RegionName), ("candidate_vto_copy_46" : RegionName), ("candidate_vto_copy_52" : RegionName), ("candidate_vto_copy_58" : RegionName), ("candidate_vto_copy_64" : RegionName), ("candidate_vto_copy_70" : RegionName)],
   [("candidate_vto_copy_41" : RegionName), ("candidate_vto_copy_47" : RegionName), ("candidate_vto_copy_53" : RegionName), ("candidate_vto_copy_59" : RegionName), ("candidate_vto_copy_65" : RegionName), ("candidate_vto_copy_71" : RegionName)],
   [("candidate_vto_copy_42" : RegionName), ("candidate_vto_copy_48" : RegionName), ("candidate_vto_copy_54" : RegionName), ("candidate_vto_copy_60" : RegionName), ("candidate_vto_copy_66" : RegionName), ("candidate_vto_copy_72" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_12", "candidate_vadd_13", "candidate_vadd_14", "candidate_vadd_15", "candidate_vadd_16", "candidate_vadd_17", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_17"]

private def ports1 : List RegionName :=
  ["candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_20", "candidate_vbmm_21", "candidate_vbmm_22", "candidate_vbmm_23", "candidate_vbmm_24", "candidate_vbmm_25", "candidate_vbmm_26", "candidate_vbmm_27", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8", "candidate_vbmm_9"]

private def ports2 : List RegionName :=
  ["candidate_vcat_10", "candidate_vcat_11", "candidate_vcat_12", "candidate_vcat_13", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp", "candidate_vexp_1", "candidate_vexp_2", "candidate_vgt_3", "candidate_vgt_4", "candidate_vgt_5", "candidate_vgt_6"]

private def ports3 : List RegionName :=
  ["candidate_vgt_7", "candidate_vgt_8", "candidate_vlogsumexp_3", "candidate_vlogsumexp_4", "candidate_vlogsumexp_5", "candidate_vmasked_fill_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmasked_fill_6", "candidate_vmasked_fill_7", "candidate_vmasked_fill_8", "candidate_vmm_10", "candidate_vmul_24", "candidate_vmul_25"]

private def ports4 : List RegionName :=
  ["candidate_vmul_26", "candidate_vmul_27", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30", "candidate_vmul_31", "candidate_vmul_32", "candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_35", "candidate_vmul_36", "candidate_vmul_37", "candidate_vmul_38", "candidate_vmul_39"]

private def ports5 : List RegionName :=
  ["candidate_vmul_40", "candidate_vmul_41", "candidate_vsoftmax_3", "candidate_vsoftmax_4", "candidate_vsoftmax_5", "candidate_vsub_10", "candidate_vsub_11", "candidate_vsub_12", "candidate_vsub_13", "candidate_vsub_14", "candidate_vsub_15", "candidate_vsub_16", "candidate_vsub_17", "candidate_vsub_18"]

private def ports6 : List RegionName :=
  ["candidate_vsub_19", "candidate_vsub_20", "candidate_vsub_9", "candidate_vsum_1", "candidate_vsum_2", "candidate_vsum_3", "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43", "candidate_vto_copy_44"]

private def ports7 : List RegionName :=
  ["candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49", "candidate_vto_copy_50", "candidate_vto_copy_51", "candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vto_copy_57", "candidate_vto_copy_58"]

private def ports8 : List RegionName :=
  ["candidate_vto_copy_59", "candidate_vto_copy_60", "candidate_vto_copy_61", "candidate_vto_copy_62", "candidate_vto_copy_63", "candidate_vto_copy_64", "candidate_vto_copy_65", "candidate_vto_copy_66", "candidate_vto_copy_67", "candidate_vto_copy_68", "candidate_vto_copy_69"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5 ++ ports6 ++ ports7 ++ ports8

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

private theorem cap5 : ports5.all sameCapacity = Bool.true := by decide +kernel

private theorem cap6 : ports6.all sameCapacity = Bool.true := by decide +kernel

private theorem cap7 : ports7.all sameCapacity = Bool.true := by decide +kernel

private theorem cap8 : ports8.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, cap5, cap6, cap7, cap8, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateAdjointSource
