import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers1 : List (RegName × RegName) :=
  [("r111_col", "r127_col"),
   ("r127_col", "r143_col"),
   ("r143_col", "r111_col"),
   ("r111_group", "r127_group"),
   ("r127_group", "r143_group"),
   ("r143_group", "r111_group"),
   ("r111_lane", "r127_lane"),
   ("r127_lane", "r143_lane"),
   ("r143_lane", "r111_lane"),
   ("r111_left", "r127_left"),
   ("r127_left", "r143_left"),
   ("r143_left", "r111_left"),
   ("r111_right", "r127_right"),
   ("r127_right", "r143_right"),
   ("r143_right", "r111_right"),
   ("r111_row", "r127_row"),
   ("r127_row", "r143_row"),
   ("r143_row", "r111_row"),
   ("r111_value", "r127_value"),
   ("r127_value", "r143_value"),
   ("r143_value", "r159_value"),
   ("r159_value", "r175_value"),
   ("r175_value", "r191_value"),
   ("r191_value", "r207_value"),
   ("r207_value", "r111_value"),
   ("r112_value", "r128_value"),
   ("r128_value", "r144_value"),
   ("r144_value", "r160_value"),
   ("r160_value", "r176_value"),
   ("r176_value", "r192_value"),
   ("r192_value", "r208_value"),
   ("r208_value", "r112_value")]

private def registerNames1 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers2 : List (RegName × RegName) :=
  [("r112_z", "r128_z"),
   ("r128_z", "r144_z"),
   ("r144_z", "r160_z"),
   ("r160_z", "r176_z"),
   ("r176_z", "r112_z"),
   ("r113_value", "r129_value"),
   ("r129_value", "r145_value"),
   ("r145_value", "r161_value"),
   ("r161_value", "r177_value"),
   ("r177_value", "r193_value"),
   ("r193_value", "r113_value"),
   ("r113_z", "r129_z"),
   ("r129_z", "r145_z"),
   ("r145_z", "r161_z"),
   ("r161_z", "r177_z"),
   ("r177_z", "r193_z"),
   ("r193_z", "r113_z"),
   ("r114_value", "r130_value"),
   ("r130_value", "r146_value"),
   ("r146_value", "r162_value"),
   ("r162_value", "r178_value"),
   ("r178_value", "r194_value"),
   ("r194_value", "r114_value"),
   ("r114_z", "r130_z"),
   ("r130_z", "r114_z"),
   ("r115_value", "r131_value"),
   ("r131_value", "r147_value"),
   ("r147_value", "r163_value"),
   ("r163_value", "r179_value"),
   ("r179_value", "r195_value"),
   ("r195_value", "r115_value")]

private def registerNames2 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers3 : List (RegName × RegName) :=
  [("r115_z", "r131_z"),
   ("r131_z", "r147_z"),
   ("r147_z", "r163_z"),
   ("r163_z", "r179_z"),
   ("r179_z", "r195_z"),
   ("r195_z", "r115_z"),
   ("r116_value", "r132_value"),
   ("r132_value", "r148_value"),
   ("r148_value", "r164_value"),
   ("r164_value", "r180_value"),
   ("r180_value", "r196_value"),
   ("r196_value", "r116_value"),
   ("r116_z", "r132_z"),
   ("r132_z", "r148_z"),
   ("r148_z", "r164_z"),
   ("r164_z", "r180_z"),
   ("r180_z", "r196_z"),
   ("r196_z", "r116_z"),
   ("r117_value", "r133_value"),
   ("r133_value", "r149_value"),
   ("r149_value", "r165_value"),
   ("r165_value", "r181_value"),
   ("r181_value", "r197_value"),
   ("r197_value", "r117_value"),
   ("r117_z", "r133_z"),
   ("r133_z", "r149_z"),
   ("r149_z", "r165_z"),
   ("r165_z", "r181_z"),
   ("r181_z", "r197_z"),
   ("r197_z", "r117_z")]

private def registerNames3 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers4 : List (RegName × RegName) :=
  [("r118_value", "r134_value"),
   ("r134_value", "r150_value"),
   ("r150_value", "r166_value"),
   ("r166_value", "r182_value"),
   ("r182_value", "r198_value"),
   ("r198_value", "r118_value"),
   ("r118_z", "r134_z"),
   ("r134_z", "r150_z"),
   ("r150_z", "r166_z"),
   ("r166_z", "r182_z"),
   ("r182_z", "r198_z"),
   ("r198_z", "r118_z"),
   ("r119_value", "r135_value"),
   ("r135_value", "r151_value"),
   ("r151_value", "r167_value"),
   ("r167_value", "r183_value"),
   ("r183_value", "r199_value"),
   ("r199_value", "r119_value"),
   ("r119_z", "r135_z"),
   ("r135_z", "r151_z"),
   ("r151_z", "r167_z"),
   ("r167_z", "r183_z"),
   ("r183_z", "r199_z"),
   ("r199_z", "r119_z"),
   ("r120_lane", "r136_lane"),
   ("r136_lane", "r152_lane"),
   ("r152_lane", "r120_lane")]

private def registerNames4 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers5 : List (RegName × RegName) :=
  [("r120_value", "r136_value"),
   ("r136_value", "r152_value"),
   ("r152_value", "r168_value"),
   ("r168_value", "r184_value"),
   ("r184_value", "r200_value"),
   ("r200_value", "r120_value"),
   ("r120_z", "r136_z"),
   ("r136_z", "r120_z"),
   ("r121_col", "r137_col"),
   ("r137_col", "r153_col"),
   ("r153_col", "r121_col"),
   ("r121_group", "r137_group"),
   ("r137_group", "r153_group"),
   ("r153_group", "r121_group"),
   ("r121_lane", "r137_lane"),
   ("r137_lane", "r153_lane"),
   ("r153_lane", "r121_lane"),
   ("r121_left", "r137_left"),
   ("r137_left", "r153_left"),
   ("r153_left", "r121_left"),
   ("r121_right", "r137_right"),
   ("r137_right", "r153_right"),
   ("r153_right", "r121_right"),
   ("r121_row", "r137_row"),
   ("r137_row", "r153_row"),
   ("r153_row", "r121_row"),
   ("r121_value", "r137_value"),
   ("r137_value", "r153_value"),
   ("r153_value", "r169_value"),
   ("r169_value", "r185_value"),
   ("r185_value", "r201_value"),
   ("r201_value", "r121_value")]

private def registerNames5 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers6 : List (RegName × RegName) :=
  [("r122_value", "r138_value"),
   ("r138_value", "r154_value"),
   ("r154_value", "r170_value"),
   ("r170_value", "r186_value"),
   ("r186_value", "r202_value"),
   ("r202_value", "r122_value"),
   ("r122_z", "r138_z"),
   ("r138_z", "r154_z"),
   ("r154_z", "r170_z"),
   ("r170_z", "r186_z"),
   ("r186_z", "r202_z"),
   ("r202_z", "r122_z"),
   ("r123_value", "r139_value"),
   ("r139_value", "r155_value"),
   ("r155_value", "r171_value"),
   ("r171_value", "r187_value"),
   ("r187_value", "r203_value"),
   ("r203_value", "r123_value"),
   ("r123_z", "r139_z"),
   ("r139_z", "r155_z"),
   ("r155_z", "r171_z"),
   ("r171_z", "r187_z"),
   ("r187_z", "r203_z"),
   ("r203_z", "r123_z"),
   ("r124_col", "r140_col"),
   ("r140_col", "r124_col"),
   ("r124_group", "r140_group"),
   ("r140_group", "r124_group"),
   ("r124_lane", "r140_lane"),
   ("r140_lane", "r124_lane"),
   ("r124_left", "r140_left"),
   ("r140_left", "r124_left")]

private def registerNames6 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers6
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers7 : List (RegName × RegName) :=
  [("r124_right", "r140_right"),
   ("r140_right", "r124_right"),
   ("r124_row", "r140_row"),
   ("r140_row", "r124_row"),
   ("r124_value", "r140_value"),
   ("r140_value", "r156_value"),
   ("r156_value", "r172_value"),
   ("r172_value", "r188_value"),
   ("r188_value", "r204_value"),
   ("r204_value", "r124_value"),
   ("r125_value", "r141_value"),
   ("r141_value", "r157_value"),
   ("r157_value", "r173_value"),
   ("r173_value", "r189_value"),
   ("r189_value", "r205_value"),
   ("r205_value", "r125_value"),
   ("r125_z", "r141_z"),
   ("r141_z", "r157_z"),
   ("r157_z", "r173_z"),
   ("r173_z", "r189_z"),
   ("r189_z", "r205_z"),
   ("r205_z", "r125_z"),
   ("r126_value", "r142_value"),
   ("r142_value", "r158_value"),
   ("r158_value", "r174_value"),
   ("r174_value", "r190_value"),
   ("r190_value", "r206_value"),
   ("r206_value", "r126_value")]

private def registerNames7 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers7
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers8 : List (RegName × RegName) :=
  [("r126_z", "r142_z"),
   ("r142_z", "r158_z"),
   ("r158_z", "r174_z"),
   ("r174_z", "r190_z"),
   ("r190_z", "r206_z"),
   ("r206_z", "r126_z"),
   ("r130_col", "r146_col"),
   ("r146_col", "r130_col"),
   ("r130_group", "r146_group"),
   ("r146_group", "r130_group"),
   ("r130_lane", "r146_lane"),
   ("r146_lane", "r130_lane"),
   ("r130_left", "r146_left"),
   ("r146_left", "r130_left"),
   ("r130_right", "r146_right"),
   ("r146_right", "r130_right"),
   ("r130_row", "r146_row"),
   ("r146_row", "r130_row"),
   ("r135_lane", "r151_lane"),
   ("r151_lane", "r135_lane"),
   ("r136_col", "r152_col"),
   ("r152_col", "r136_col"),
   ("r136_group", "r152_group"),
   ("r152_group", "r136_group"),
   ("r136_left", "r152_left"),
   ("r152_left", "r136_left"),
   ("r136_right", "r152_right"),
   ("r152_right", "r136_right"),
   ("r136_row", "r152_row"),
   ("r152_row", "r136_row")]

private def registerNames8 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers9 : List (RegName × RegName) :=
  [("r140_z", "r156_z"),
   ("r156_z", "r172_z"),
   ("r172_z", "r188_z"),
   ("r188_z", "r204_z"),
   ("r204_z", "r140_z"),
   ("r143_z", "r159_z"),
   ("r159_z", "r175_z"),
   ("r175_z", "r143_z"),
   ("r146_z", "r162_z"),
   ("r162_z", "r178_z"),
   ("r178_z", "r194_z"),
   ("r194_z", "r146_z"),
   ("r152_z", "r168_z"),
   ("r168_z", "r184_z"),
   ("r184_z", "r200_z"),
   ("r200_z", "r152_z"),
   ("r153_z", "r169_z"),
   ("r169_z", "r185_z"),
   ("r185_z", "r201_z"),
   ("r201_z", "r153_z"),
   ("r164_lane", "r180_lane"),
   ("r180_lane", "r164_lane"),
   ("r175_col", "r191_col"),
   ("r191_col", "r207_col"),
   ("r207_col", "r175_col"),
   ("r175_lane", "r191_lane"),
   ("r191_lane", "r207_lane"),
   ("r207_lane", "r175_lane"),
   ("r175_left", "r191_left"),
   ("r191_left", "r207_left"),
   ("r207_left", "r175_left")]

private def registerNames9 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registers10 : List (RegName × RegName) :=
  [("r175_right", "r191_right"),
   ("r191_right", "r207_right"),
   ("r207_right", "r175_right"),
   ("r175_row", "r191_row"),
   ("r191_row", "r207_row"),
   ("r207_row", "r175_row"),
   ("r176_col", "r192_col"),
   ("r192_col", "r176_col"),
   ("r176_lane", "r192_lane"),
   ("r192_lane", "r176_lane"),
   ("r176_left", "r192_left"),
   ("r192_left", "r176_left"),
   ("r176_right", "r192_right"),
   ("r192_right", "r176_right"),
   ("r176_row", "r192_row"),
   ("r192_row", "r176_row"),
   ("r181_lane", "r197_lane"),
   ("r197_lane", "r181_lane"),
   ("r192_z", "r208_z"),
   ("r208_z", "r192_z")]

private def registerNames10 : RegName ≃ RegName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def registerNames : RegName ≃ RegName :=
  registerNames1.trans (registerNames2.trans (registerNames3.trans (registerNames4.trans (registerNames5.trans (registerNames6.trans (registerNames7.trans (registerNames8.trans (registerNames9.trans (registerNames10)))))))))

private def regions1 : List (RegionName × RegionName) :=
  [("candidate_vadd_11", "candidate_vadd_13"),
   ("candidate_vadd_13", "candidate_vadd_11"),
   ("candidate_vbmm_11", "candidate_vbmm_19"),
   ("candidate_vbmm_19", "candidate_vbmm_15"),
   ("candidate_vbmm_15", "candidate_vbmm_11"),
   ("candidate_vbmm_12", "candidate_vbmm_20"),
   ("candidate_vbmm_20", "candidate_vbmm_16"),
   ("candidate_vbmm_16", "candidate_vbmm_12"),
   ("candidate_vbmm_13", "candidate_vbmm_21"),
   ("candidate_vbmm_21", "candidate_vbmm_17"),
   ("candidate_vbmm_17", "candidate_vbmm_13"),
   ("candidate_vbmm_14", "candidate_vbmm_18"),
   ("candidate_vbmm_18", "candidate_vbmm_14"),
   ("candidate_vcat_10", "candidate_vcat_7"),
   ("candidate_vcat_7", "candidate_vcat_8"),
   ("candidate_vcat_8", "candidate_vcat_9"),
   ("candidate_vcat_9", "candidate_vcat_10"),
   ("candidate_vcat_11", "candidate_vcat_12"),
   ("candidate_vcat_12", "candidate_vcat_13"),
   ("candidate_vcat_13", "candidate_vcat_11"),
   ("candidate_vcat_5", "candidate_vcat_6"),
   ("candidate_vcat_6", "candidate_vcat_5"),
   ("candidate_vexp_1", "candidate_vexp_2"),
   ("candidate_vexp_2", "candidate_vexp_1")]

private def regionNames1 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions2 : List (RegionName × RegionName) :=
  [("candidate_vgt_3", "candidate_vgt_5"),
   ("candidate_vgt_5", "candidate_vgt_3"),
   ("candidate_vmasked_fill_5", "candidate_vmasked_fill_7"),
   ("candidate_vmasked_fill_7", "candidate_vmasked_fill_5")]

private def regionNames2 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions3 : List (RegionName × RegionName) :=
  [("candidate_vmul_33", "candidate_vmul_34"),
   ("candidate_vmul_34", "candidate_vmul_35"),
   ("candidate_vmul_35", "candidate_vmul_36"),
   ("candidate_vmul_36", "candidate_vmul_37"),
   ("candidate_vmul_37", "candidate_vmul_38"),
   ("candidate_vmul_38", "candidate_vmul_39"),
   ("candidate_vmul_39", "candidate_vmul_40"),
   ("candidate_vmul_40", "candidate_vmul_41"),
   ("candidate_vmul_41", "candidate_vmul_42"),
   ("candidate_vmul_42", "candidate_vmul_43"),
   ("candidate_vmul_43", "candidate_vmul_44"),
   ("candidate_vmul_44", "candidate_vmul_45"),
   ("candidate_vmul_45", "candidate_vmul_46"),
   ("candidate_vmul_46", "candidate_vmul_47"),
   ("candidate_vmul_47", "candidate_vmul_48"),
   ("candidate_vmul_48", "candidate_vmul_49"),
   ("candidate_vmul_49", "candidate_vmul_50"),
   ("candidate_vmul_50", "candidate_vmul_51"),
   ("candidate_vmul_51", "candidate_vmul_52"),
   ("candidate_vmul_52", "candidate_vmul_53"),
   ("candidate_vmul_53", "candidate_vmul_54"),
   ("candidate_vmul_54", "candidate_vmul_55"),
   ("candidate_vmul_55", "candidate_vmul_33")]

private def regionNames3 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions4 : List (RegionName × RegionName) :=
  [("candidate_vneg", "candidate_vneg_2"),
   ("candidate_vneg_2", "candidate_vneg"),
   ("candidate_vneg_1", "candidate_vneg_3"),
   ("candidate_vneg_3", "candidate_vneg_1"),
   ("candidate_vsub_10", "candidate_vsub_9"),
   ("candidate_vsub_9", "candidate_vsub_8"),
   ("candidate_vsub_8", "candidate_vsub_11"),
   ("candidate_vsub_11", "candidate_vsub_10"),
   ("candidate_vsum_2", "candidate_vsum_3"),
   ("candidate_vsum_3", "candidate_vsum_5"),
   ("candidate_vsum_5", "candidate_vsum_7"),
   ("candidate_vsum_7", "candidate_vsum_2"),
   ("candidate_vsum_4", "candidate_vsum_6"),
   ("candidate_vsum_6", "candidate_vsum_4"),
   ("candidate_vto_copy_16", "candidate_vto_copy_18"),
   ("candidate_vto_copy_18", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_16")]

private def regionNames4 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regions5 : List (RegionName × RegionName) :=
  [("candidate_vto_copy_39", "candidate_vto_copy_51"),
   ("candidate_vto_copy_51", "candidate_vto_copy_50"),
   ("candidate_vto_copy_50", "candidate_vto_copy_49"),
   ("candidate_vto_copy_49", "candidate_vto_copy_48"),
   ("candidate_vto_copy_48", "candidate_vto_copy_47"),
   ("candidate_vto_copy_47", "candidate_vto_copy_46"),
   ("candidate_vto_copy_46", "candidate_vto_copy_45"),
   ("candidate_vto_copy_45", "candidate_vto_copy_44"),
   ("candidate_vto_copy_44", "candidate_vto_copy_43"),
   ("candidate_vto_copy_43", "candidate_vto_copy_41"),
   ("candidate_vto_copy_41", "candidate_vto_copy_39"),
   ("candidate_vto_copy_40", "candidate_vto_copy_42"),
   ("candidate_vto_copy_42", "candidate_vto_copy_40"),
   ("candidate_vto_copy_52", "candidate_vto_copy_53"),
   ("candidate_vto_copy_53", "candidate_vto_copy_54"),
   ("candidate_vto_copy_54", "candidate_vto_copy_55"),
   ("candidate_vto_copy_55", "candidate_vto_copy_56"),
   ("candidate_vto_copy_56", "candidate_vto_copy_52")]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
