import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateBackwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r106_value"),
   ("r100_z", "r106_z"),
   ("r101_col", "r95_col"),
   ("r101_group", "r95_group"),
   ("r101_lane", "r95_lane"),
   ("r101_left", "r95_left"),
   ("r101_right", "r95_right"),
   ("r101_row", "r95_row"),
   ("r101_value", "r107_value"),
   ("r101_z", "r107_z"),
   ("r102_value", "r108_value"),
   ("r102_z", "r108_z"),
   ("r103_value", "r109_value"),
   ("r103_z", "r109_z"),
   ("r104_lane", "r110_lane"),
   ("r104_value", "r110_value"),
   ("r104_z", "r110_z"),
   ("r105_col", "r111_col"),
   ("r105_group", "r111_group"),
   ("r105_lane", "r111_lane"),
   ("r105_left", "r111_left"),
   ("r105_right", "r111_right"),
   ("r105_row", "r111_row"),
   ("r105_value", "r111_value"),
   ("r105_z", "r93_z"),
   ("r106_value", "r112_value"),
   ("r106_z", "r112_z"),
   ("r107_value", "r113_value"),
   ("r107_z", "r113_z"),
   ("r108_col", "r114_col"),
   ("r108_group", "r114_group"),
   ("r108_lane", "r114_lane"),
   ("r108_left", "r114_left"),
   ("r108_right", "r114_right"),
   ("r108_row", "r114_row"),
   ("r108_value", "r114_value"),
   ("r108_z", "r90_z"),
   ("r109_value", "r115_value"),
   ("r109_z", "r115_z"),
   ("r110_lane", "r104_lane"),
   ("r110_value", "r116_value"),
   ("r110_z", "r116_z"),
   ("r111_col", "r117_col"),
   ("r111_group", "r117_group"),
   ("r111_lane", "r117_lane"),
   ("r111_left", "r117_left"),
   ("r111_right", "r117_right"),
   ("r111_row", "r117_row"),
   ("r111_value", "r117_value"),
   ("r112_value", "r118_value"),
   ("r112_z", "r118_z"),
   ("r113_value", "r119_value"),
   ("r113_z", "r119_z"),
   ("r114_col", "r120_col"),
   ("r114_group", "r120_group"),
   ("r114_lane", "r120_lane"),
   ("r114_left", "r120_left"),
   ("r114_right", "r120_right"),
   ("r114_row", "r120_row"),
   ("r114_value", "r120_value"),
   ("r115_value", "r121_value"),
   ("r115_z", "r121_z"),
   ("r116_value", "r122_value"),
   ("r116_z", "r122_z"),
   ("r117_col", "r105_col"),
   ("r117_group", "r105_group"),
   ("r117_lane", "r105_lane"),
   ("r117_left", "r105_left"),
   ("r117_right", "r105_right"),
   ("r117_row", "r105_row"),
   ("r117_value", "r123_value"),
   ("r117_z", "r123_z"),
   ("r118_value", "r124_value"),
   ("r118_z", "r124_z"),
   ("r119_value", "r125_value"),
   ("r119_z", "r125_z"),
   ("r120_col", "r108_col"),
   ("r120_group", "r108_group"),
   ("r120_lane", "r108_lane"),
   ("r120_left", "r108_left"),
   ("r120_right", "r108_right"),
   ("r120_row", "r108_row"),
   ("r120_value", "r126_value"),
   ("r120_z", "r126_z"),
   ("r121_col", "r127_col"),
   ("r121_group", "r127_group"),
   ("r121_lane", "r127_lane"),
   ("r121_left", "r127_left"),
   ("r121_right", "r127_right"),
   ("r121_row", "r127_row"),
   ("r121_value", "r127_value"),
   ("r121_z", "r91_z"),
   ("r122_value", "r128_value"),
   ("r122_z", "r128_z"),
   ("r123_value", "r129_value"),
   ("r123_z", "r129_z"),
   ("r124_value", "r130_value"),
   ("r124_z", "r130_z"),
   ("r125_value", "r131_value"),
   ("r125_z", "r131_z"),
   ("r126_value", "r132_value"),
   ("r126_z", "r132_z"),
   ("r127_col", "r121_col"),
   ("r127_group", "r121_group"),
   ("r127_lane", "r121_lane"),
   ("r127_left", "r121_left"),
   ("r127_right", "r121_right"),
   ("r127_row", "r121_row"),
   ("r127_value", "r133_value"),
   ("r127_z", "r133_z"),
   ("r128_value", "r134_value"),
   ("r128_z", "r134_z"),
   ("r129_value", "r135_value"),
   ("r129_z", "r135_z"),
   ("r130_lane", "r136_lane"),
   ("r130_value", "r136_value"),
   ("r130_z", "r136_z"),
   ("r131_col", "r137_col"),
   ("r131_group", "r137_group"),
   ("r131_lane", "r137_lane"),
   ("r131_left", "r137_left"),
   ("r131_right", "r137_right"),
   ("r131_row", "r137_row"),
   ("r131_value", "r137_value"),
   ("r131_z", "r101_z"),
   ("r132_value", "r138_value"),
   ("r132_z", "r138_z"),
   ("r133_value", "r139_value"),
   ("r133_z", "r139_z"),
   ("r134_col", "r140_col"),
   ("r134_group", "r140_group"),
   ("r134_lane", "r140_lane"),
   ("r134_left", "r140_left"),
   ("r134_right", "r140_right"),
   ("r134_row", "r140_row"),
   ("r134_value", "r140_value"),
   ("r134_z", "r92_z"),
   ("r135_value", "r141_value"),
   ("r135_z", "r141_z"),
   ("r136_lane", "r130_lane"),
   ("r136_value", "r142_value"),
   ("r136_z", "r142_z"),
   ("r137_col", "r143_col"),
   ("r137_group", "r143_group"),
   ("r137_lane", "r143_lane"),
   ("r137_left", "r143_left"),
   ("r137_right", "r143_right"),
   ("r137_row", "r143_row"),
   ("r137_value", "r143_value"),
   ("r138_value", "r144_value"),
   ("r138_z", "r144_z"),
   ("r139_value", "r145_value"),
   ("r139_z", "r145_z"),
   ("r140_col", "r146_col"),
   ("r140_group", "r146_group"),
   ("r140_lane", "r146_lane"),
   ("r140_left", "r146_left"),
   ("r140_right", "r146_right"),
   ("r140_row", "r146_row"),
   ("r140_value", "r146_value"),
   ("r141_value", "r147_value"),
   ("r141_z", "r147_z"),
   ("r142_value", "r148_value"),
   ("r142_z", "r148_z"),
   ("r143_col", "r131_col"),
   ("r143_group", "r131_group"),
   ("r143_lane", "r131_lane"),
   ("r143_left", "r131_left"),
   ("r143_right", "r131_right"),
   ("r143_row", "r131_row"),
   ("r143_value", "r149_value"),
   ("r143_z", "r149_z"),
   ("r144_value", "r150_value"),
   ("r144_z", "r150_z"),
   ("r145_value", "r91_value"),
   ("r145_z", "r127_z"),
   ("r146_col", "r134_col"),
   ("r146_group", "r134_group"),
   ("r146_lane", "r134_lane"),
   ("r146_left", "r134_left"),
   ("r146_right", "r134_right"),
   ("r146_row", "r134_row"),
   ("r146_value", "r92_value"),
   ("r147_value", "r93_value"),
   ("r147_z", "r117_z"),
   ("r148_value", "r94_value"),
   ("r148_z", "r94_z"),
   ("r149_value", "r95_value"),
   ("r149_z", "r143_z"),
   ("r150_value", "r90_value"),
   ("r150_z", "r120_z"),
   ("r90_value", "r96_value"),
   ("r90_z", "r96_z"),
   ("r91_value", "r97_value"),
   ("r91_z", "r97_z"),
   ("r92_value", "r98_value"),
   ("r92_z", "r98_z"),
   ("r93_value", "r99_value"),
   ("r93_z", "r99_z"),
   ("r94_value", "r100_value"),
   ("r94_z", "r100_z"),
   ("r95_col", "r101_col"),
   ("r95_group", "r101_group"),
   ("r95_lane", "r101_lane"),
   ("r95_left", "r101_left"),
   ("r95_right", "r101_right"),
   ("r95_row", "r101_row"),
   ("r95_value", "r101_value"),
   ("r96_value", "r102_value"),
   ("r96_z", "r102_z"),
   ("r97_value", "r103_value"),
   ("r97_z", "r103_z"),
   ("r98_value", "r104_value"),
   ("r98_z", "r104_z"),
   ("r99_value", "r105_value"),
   ("r99_z", "r105_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vcat_10", "candidate_vcat_4"),
   ("candidate_vcat_3", "candidate_vcat_5"),
   ("candidate_vcat_4", "candidate_vcat_6"),
   ("candidate_vcat_5", "candidate_vcat_7"),
   ("candidate_vcat_6", "candidate_vcat_8"),
   ("candidate_vcat_7", "candidate_vcat_9"),
   ("candidate_vcat_8", "candidate_vcat_10"),
   ("candidate_vcat_9", "candidate_vcat_3"),
   ("candidate_vexp_1", "candidate_vexp_2"),
   ("candidate_vexp_2", "candidate_vexp_1"),
   ("candidate_vmul_21", "candidate_vmul_22"),
   ("candidate_vmul_22", "candidate_vmul_23"),
   ("candidate_vmul_23", "candidate_vmul_24"),
   ("candidate_vmul_24", "candidate_vmul_25"),
   ("candidate_vmul_25", "candidate_vmul_26"),
   ("candidate_vmul_26", "candidate_vmul_28"),
   ("candidate_vmul_27", "candidate_vmul_29"),
   ("candidate_vmul_28", "candidate_vmul_30"),
   ("candidate_vmul_29", "candidate_vmul_31"),
   ("candidate_vmul_30", "candidate_vmul_32"),
   ("candidate_vmul_31", "candidate_vmul_27"),
   ("candidate_vmul_32", "candidate_vmul_21"),
   ("candidate_vsub_10", "candidate_vsub_7"),
   ("candidate_vsub_7", "candidate_vsub_8"),
   ("candidate_vsub_8", "candidate_vsub_9"),
   ("candidate_vsub_9", "candidate_vsub_10"),
   ("candidate_vsum_2", "candidate_vsum_3"),
   ("candidate_vsum_3", "candidate_vsum_2"),
   ("candidate_vto_copy_30", "candidate_vto_copy_34"),
   ("candidate_vto_copy_31", "candidate_vto_copy_35"),
   ("candidate_vto_copy_32", "candidate_vto_copy_36"),
   ("candidate_vto_copy_33", "candidate_vto_copy_37"),
   ("candidate_vto_copy_34", "candidate_vto_copy_38"),
   ("candidate_vto_copy_35", "candidate_vto_copy_39"),
   ("candidate_vto_copy_36", "candidate_vto_copy_40"),
   ("candidate_vto_copy_37", "candidate_vto_copy_41"),
   ("candidate_vto_copy_38", "candidate_vto_copy_43"),
   ("candidate_vto_copy_39", "candidate_vto_copy_44"),
   ("candidate_vto_copy_40", "candidate_vto_copy_45"),
   ("candidate_vto_copy_41", "candidate_vto_copy_46"),
   ("candidate_vto_copy_42", "candidate_vto_copy_47"),
   ("candidate_vto_copy_43", "candidate_vto_copy_48"),
   ("candidate_vto_copy_44", "candidate_vto_copy_49"),
   ("candidate_vto_copy_45", "candidate_vto_copy_50"),
   ("candidate_vto_copy_46", "candidate_vto_copy_33"),
   ("candidate_vto_copy_47", "candidate_vto_copy_42"),
   ("candidate_vto_copy_48", "candidate_vto_copy_30"),
   ("candidate_vto_copy_49", "candidate_vto_copy_31"),
   ("candidate_vto_copy_50", "candidate_vto_copy_32")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_reuse_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_reuse_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vbmm_10", "candidate_vbmm_11",
   "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_15",
   "candidate_vbmm_3", "candidate_vbmm_5", "candidate_vbmm_6", "candidate_vbmm_7",
   "candidate_vbmm_8", "candidate_vbmm_9", "candidate_vcat_3", "candidate_vcat_4",
   "candidate_vcat_5", "candidate_vcat_6", "candidate_vcat_7", "candidate_vcat_8",
   "candidate_vexp", "candidate_vexp_1", "candidate_vgt_2", "candidate_vgt_3",
   "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmm_8", "candidate_vmul_21",
   "candidate_vmul_22", "candidate_vmul_23", "candidate_vmul_24", "candidate_vmul_25",
   "candidate_vmul_26", "candidate_vmul_27", "candidate_vmul_28", "candidate_vmul_29",
   "candidate_vmul_30", "candidate_vsub_4", "candidate_vsub_5", "candidate_vsub_6",
   "candidate_vsub_7", "candidate_vsub_8", "candidate_vsub_9", "candidate_vsum_1",
   "candidate_vsum_2", "candidate_vto_copy_30", "candidate_vto_copy_31", "candidate_vto_copy_32",
   "candidate_vto_copy_33", "candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vto_copy_36",
   "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40",
   "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43", "candidate_vto_copy_44",
   "candidate_vto_copy_45"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateBackwardSource
