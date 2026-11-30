import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r109_value"),
   ("r100_z", "r109_z"),
   ("r101_col", "r110_col"),
   ("r101_group", "r110_group"),
   ("r101_lane", "r110_lane"),
   ("r101_left", "r110_left"),
   ("r101_right", "r110_right"),
   ("r101_row", "r110_row"),
   ("r101_value", "r110_value"),
   ("r101_z", "r83_z"),
   ("r102_value", "r111_value"),
   ("r102_z", "r111_z"),
   ("r103_lane", "r94_lane"),
   ("r103_value", "r112_value"),
   ("r103_z", "r112_z"),
   ("r104_col", "r113_col"),
   ("r104_group", "r113_group"),
   ("r104_lane", "r113_lane"),
   ("r104_left", "r113_left"),
   ("r104_right", "r113_right"),
   ("r104_row", "r113_row"),
   ("r104_value", "r113_value"),
   ("r105_value", "r114_value"),
   ("r105_z", "r114_z"),
   ("r106_value", "r97_value"),
   ("r106_z", "r97_z"),
   ("r107_col", "r98_col"),
   ("r107_group", "r98_group"),
   ("r107_lane", "r98_lane"),
   ("r107_left", "r98_left"),
   ("r107_right", "r98_right"),
   ("r107_row", "r98_row"),
   ("r107_value", "r98_value"),
   ("r108_value", "r117_value"),
   ("r108_z", "r117_z"),
   ("r109_value", "r118_value"),
   ("r109_z", "r118_z"),
   ("r110_col", "r101_col"),
   ("r110_group", "r101_group"),
   ("r110_lane", "r101_lane"),
   ("r110_left", "r101_left"),
   ("r110_right", "r101_right"),
   ("r110_row", "r101_row"),
   ("r110_value", "r119_value"),
   ("r110_z", "r119_z"),
   ("r111_value", "r84_value"),
   ("r111_z", "r84_z"),
   ("r112_value", "r94_value"),
   ("r112_z", "r94_z"),
   ("r113_col", "r95_col"),
   ("r113_group", "r95_group"),
   ("r113_lane", "r95_lane"),
   ("r113_left", "r95_left"),
   ("r113_right", "r95_right"),
   ("r113_row", "r95_row"),
   ("r113_value", "r95_value"),
   ("r114_value", "r96_value"),
   ("r114_z", "r96_z"),
   ("r117_value", "r126_value"),
   ("r117_z", "r126_z"),
   ("r118_value", "r127_value"),
   ("r118_z", "r127_z"),
   ("r119_value", "r128_value"),
   ("r119_z", "r128_z"),
   ("r120_lane", "r129_lane"),
   ("r120_value", "r129_value"),
   ("r120_z", "r129_z"),
   ("r121_col", "r130_col"),
   ("r121_group", "r130_group"),
   ("r121_lane", "r130_lane"),
   ("r121_left", "r130_left"),
   ("r121_right", "r130_right"),
   ("r121_row", "r130_row"),
   ("r121_value", "r130_value"),
   ("r122_value", "r131_value"),
   ("r122_z", "r131_z"),
   ("r123_value", "r132_value"),
   ("r123_z", "r132_z"),
   ("r124_col", "r133_col"),
   ("r124_group", "r133_group"),
   ("r124_lane", "r133_lane"),
   ("r124_left", "r133_left"),
   ("r124_right", "r133_right"),
   ("r124_row", "r133_row"),
   ("r124_value", "r133_value"),
   ("r125_value", "r134_value"),
   ("r125_z", "r134_z"),
   ("r126_value", "r135_value"),
   ("r126_z", "r135_z"),
   ("r127_col", "r136_col"),
   ("r127_group", "r136_group"),
   ("r127_lane", "r136_lane"),
   ("r127_left", "r136_left"),
   ("r127_right", "r136_right"),
   ("r127_row", "r136_row"),
   ("r127_value", "r136_value"),
   ("r127_z", "r82_z"),
   ("r128_value", "r137_value"),
   ("r128_z", "r137_z"),
   ("r129_lane", "r120_lane"),
   ("r129_value", "r138_value"),
   ("r129_z", "r138_z"),
   ("r130_col", "r139_col"),
   ("r130_group", "r139_group"),
   ("r130_lane", "r139_lane"),
   ("r130_left", "r139_left"),
   ("r130_right", "r139_right"),
   ("r130_row", "r139_row"),
   ("r130_value", "r139_value"),
   ("r131_value", "r140_value"),
   ("r131_z", "r140_z"),
   ("r132_value", "r141_value"),
   ("r132_z", "r141_z"),
   ("r133_col", "r124_col"),
   ("r133_group", "r124_group"),
   ("r133_lane", "r124_lane"),
   ("r133_left", "r124_left"),
   ("r133_right", "r124_right"),
   ("r133_row", "r124_row"),
   ("r133_value", "r142_value"),
   ("r133_z", "r142_z"),
   ("r134_value", "r143_value"),
   ("r134_z", "r143_z"),
   ("r135_lane", "r144_lane"),
   ("r135_value", "r144_value"),
   ("r135_z", "r144_z"),
   ("r136_col", "r145_col"),
   ("r136_group", "r145_group"),
   ("r136_lane", "r145_lane"),
   ("r136_left", "r145_left"),
   ("r136_right", "r145_right"),
   ("r136_row", "r145_row"),
   ("r136_value", "r145_value"),
   ("r137_col", "r146_col"),
   ("r137_group", "r146_group"),
   ("r137_lane", "r146_lane"),
   ("r137_left", "r146_left"),
   ("r137_right", "r146_right"),
   ("r137_row", "r146_row"),
   ("r137_value", "r146_value"),
   ("r137_z", "r110_z"),
   ("r138_value", "r147_value"),
   ("r138_z", "r147_z"),
   ("r139_col", "r121_col"),
   ("r139_group", "r121_group"),
   ("r139_lane", "r121_lane"),
   ("r139_left", "r121_left"),
   ("r139_right", "r121_right"),
   ("r139_row", "r121_row"),
   ("r139_value", "r121_value"),
   ("r140_value", "r122_value"),
   ("r140_z", "r122_z"),
   ("r141_value", "r123_value"),
   ("r141_z", "r123_z"),
   ("r142_value", "r124_value"),
   ("r142_z", "r133_z"),
   ("r143_value", "r125_value"),
   ("r143_z", "r125_z"),
   ("r144_lane", "r135_lane"),
   ("r144_value", "r99_value"),
   ("r144_z", "r99_z"),
   ("r145_col", "r127_col"),
   ("r145_group", "r127_group"),
   ("r145_lane", "r127_lane"),
   ("r145_left", "r127_left"),
   ("r145_right", "r127_right"),
   ("r145_row", "r127_row"),
   ("r145_value", "r82_value"),
   ("r146_col", "r137_col"),
   ("r146_group", "r137_group"),
   ("r146_lane", "r137_lane"),
   ("r146_left", "r137_left"),
   ("r146_right", "r137_right"),
   ("r146_row", "r137_row"),
   ("r146_value", "r83_value"),
   ("r147_value", "r120_value"),
   ("r147_z", "r120_z"),
   ("r82_value", "r91_value"),
   ("r82_z", "r91_z"),
   ("r83_value", "r92_value"),
   ("r83_z", "r92_z"),
   ("r84_value", "r93_value"),
   ("r84_z", "r93_z"),
   ("r91_value", "r100_value"),
   ("r91_z", "r100_z"),
   ("r92_value", "r101_value"),
   ("r92_z", "r101_z"),
   ("r93_value", "r102_value"),
   ("r93_z", "r102_z"),
   ("r94_lane", "r103_lane"),
   ("r94_value", "r103_value"),
   ("r94_z", "r103_z"),
   ("r95_col", "r104_col"),
   ("r95_group", "r104_group"),
   ("r95_lane", "r104_lane"),
   ("r95_left", "r104_left"),
   ("r95_right", "r104_right"),
   ("r95_row", "r104_row"),
   ("r95_value", "r104_value"),
   ("r96_value", "r105_value"),
   ("r96_z", "r105_z"),
   ("r97_value", "r106_value"),
   ("r97_z", "r106_z"),
   ("r98_col", "r107_col"),
   ("r98_group", "r107_group"),
   ("r98_lane", "r107_lane"),
   ("r98_left", "r107_left"),
   ("r98_right", "r107_right"),
   ("r98_row", "r107_row"),
   ("r98_value", "r107_value"),
   ("r99_value", "r108_value"),
   ("r99_z", "r108_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_11", "candidate_vbmm_13"),
   ("candidate_vbmm_12", "candidate_vbmm_14"),
   ("candidate_vbmm_13", "candidate_vbmm_15"),
   ("candidate_vbmm_14", "candidate_vbmm_16"),
   ("candidate_vbmm_15", "candidate_vbmm_11"),
   ("candidate_vbmm_16", "candidate_vbmm_18"),
   ("candidate_vbmm_17", "candidate_vbmm_19"),
   ("candidate_vbmm_18", "candidate_vbmm_20"),
   ("candidate_vbmm_19", "candidate_vbmm_21"),
   ("candidate_vbmm_20", "candidate_vbmm_22"),
   ("candidate_vbmm_21", "candidate_vbmm_23"),
   ("candidate_vbmm_22", "candidate_vbmm_12"),
   ("candidate_vbmm_23", "candidate_vbmm_17"),
   ("candidate_vbmm_5", "candidate_vbmm_7"),
   ("candidate_vbmm_7", "candidate_vbmm_5"),
   ("candidate_vmul_24", "candidate_vmul_28"),
   ("candidate_vmul_25", "candidate_vmul_29"),
   ("candidate_vmul_26", "candidate_vmul_30"),
   ("candidate_vmul_27", "candidate_vmul_31"),
   ("candidate_vmul_28", "candidate_vmul_24"),
   ("candidate_vmul_29", "candidate_vmul_33"),
   ("candidate_vmul_30", "candidate_vmul_34"),
   ("candidate_vmul_31", "candidate_vmul_35"),
   ("candidate_vmul_32", "candidate_vmul_36"),
   ("candidate_vmul_33", "candidate_vmul_25"),
   ("candidate_vmul_34", "candidate_vmul_26"),
   ("candidate_vmul_35", "candidate_vmul_27"),
   ("candidate_vmul_36", "candidate_vmul_32"),
   ("candidate_vsub_10", "candidate_vsub_8"),
   ("candidate_vsub_11", "candidate_vsub_9"),
   ("candidate_vsub_5", "candidate_vsub_7"),
   ("candidate_vsub_6", "candidate_vsub_10"),
   ("candidate_vsub_7", "candidate_vsub_5"),
   ("candidate_vsub_8", "candidate_vsub_6"),
   ("candidate_vsub_9", "candidate_vsub_11"),
   ("candidate_vto_copy_36", "candidate_vto_copy_44"),
   ("candidate_vto_copy_37", "candidate_vto_copy_45"),
   ("candidate_vto_copy_38", "candidate_vto_copy_46"),
   ("candidate_vto_copy_39", "candidate_vto_copy_47"),
   ("candidate_vto_copy_40", "candidate_vto_copy_48"),
   ("candidate_vto_copy_41", "candidate_vto_copy_49"),
   ("candidate_vto_copy_42", "candidate_vto_copy_50"),
   ("candidate_vto_copy_43", "candidate_vto_copy_51"),
   ("candidate_vto_copy_44", "candidate_vto_copy_52"),
   ("candidate_vto_copy_45", "candidate_vto_copy_53"),
   ("candidate_vto_copy_46", "candidate_vto_copy_54"),
   ("candidate_vto_copy_47", "candidate_vto_copy_55"),
   ("candidate_vto_copy_48", "candidate_vto_copy_56"),
   ("candidate_vto_copy_49", "candidate_vto_copy_57"),
   ("candidate_vto_copy_50", "candidate_vto_copy_58"),
   ("candidate_vto_copy_51", "candidate_vto_copy_59"),
   ("candidate_vto_copy_52", "candidate_vto_copy_36"),
   ("candidate_vto_copy_53", "candidate_vto_copy_37"),
   ("candidate_vto_copy_54", "candidate_vto_copy_38"),
   ("candidate_vto_copy_55", "candidate_vto_copy_39"),
   ("candidate_vto_copy_56", "candidate_vto_copy_40"),
   ("candidate_vto_copy_57", "candidate_vto_copy_41"),
   ("candidate_vto_copy_58", "candidate_vto_copy_42"),
   ("candidate_vto_copy_59", "candidate_vto_copy_43")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13",
   "candidate_vbmm_14", "candidate_vbmm_16", "candidate_vbmm_17", "candidate_vbmm_18",
   "candidate_vbmm_19", "candidate_vbmm_20", "candidate_vbmm_21", "candidate_vbmm_5",
   "candidate_vcat_5", "candidate_vcat_6", "candidate_vcat_7", "candidate_vcat_8",
   "candidate_vcat_9", "candidate_vexp", "candidate_vexp_1", "candidate_vmasked_fill_6",
   "candidate_vmasked_fill_7", "candidate_vmm_8", "candidate_vmul_24", "candidate_vmul_25",
   "candidate_vmul_26", "candidate_vmul_27", "candidate_vmul_29", "candidate_vmul_30",
   "candidate_vmul_31", "candidate_vmul_32", "candidate_vsub_10", "candidate_vsub_11",
   "candidate_vsub_7", "candidate_vsub_8", "candidate_vsum_1", "candidate_vsum_2",
   "candidate_vsum_3", "candidate_vto_copy_36", "candidate_vto_copy_37", "candidate_vto_copy_38",
   "candidate_vto_copy_39", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42",
   "candidate_vto_copy_43", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46",
   "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49", "candidate_vto_copy_5",
   "candidate_vto_copy_50", "candidate_vto_copy_51"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateGradientSource
