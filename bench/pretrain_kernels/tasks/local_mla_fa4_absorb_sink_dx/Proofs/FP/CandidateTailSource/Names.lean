import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r132_value", "r138_value"),
   ("r132_z", "r138_z"),
   ("r133_value", "r139_value"),
   ("r133_z", "r139_z"),
   ("r134_value", "r140_value"),
   ("r134_z", "r140_z"),
   ("r135_lane", "r141_lane"),
   ("r135_value", "r141_value"),
   ("r135_z", "r141_z"),
   ("r136_col", "r142_col"),
   ("r136_group", "r142_group"),
   ("r136_lane", "r142_lane"),
   ("r136_left", "r142_left"),
   ("r136_right", "r142_right"),
   ("r136_row", "r142_row"),
   ("r136_value", "r142_value"),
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
   ("r140_value", "r146_value"),
   ("r140_z", "r146_z"),
   ("r141_lane", "r135_lane"),
   ("r141_value", "r147_value"),
   ("r141_z", "r147_z"),
   ("r142_col", "r136_col"),
   ("r142_group", "r136_group"),
   ("r142_lane", "r136_lane"),
   ("r142_left", "r136_left"),
   ("r142_right", "r136_right"),
   ("r142_row", "r136_row"),
   ("r142_value", "r148_value"),
   ("r142_z", "r148_z"),
   ("r143_col", "r137_col"),
   ("r143_group", "r137_group"),
   ("r143_lane", "r137_lane"),
   ("r143_left", "r137_left"),
   ("r143_right", "r137_right"),
   ("r143_row", "r137_row"),
   ("r143_value", "r149_value"),
   ("r143_z", "r149_z"),
   ("r144_value", "r150_value"),
   ("r144_z", "r150_z"),
   ("r145_value", "r151_value"),
   ("r145_z", "r151_z"),
   ("r146_value", "r152_value"),
   ("r146_z", "r152_z"),
   ("r147_value", "r153_value"),
   ("r147_z", "r153_z"),
   ("r148_value", "r154_value"),
   ("r148_z", "r154_z"),
   ("r149_value", "r155_value"),
   ("r149_z", "r155_z"),
   ("r150_value", "r156_value"),
   ("r150_z", "r156_z"),
   ("r151_value", "r157_value"),
   ("r151_z", "r157_z"),
   ("r152_value", "r158_value"),
   ("r152_z", "r158_z"),
   ("r153_value", "r159_value"),
   ("r153_z", "r159_z"),
   ("r154_value", "r160_value"),
   ("r154_z", "r160_z"),
   ("r155_value", "r161_value"),
   ("r155_z", "r161_z"),
   ("r156_value", "r162_value"),
   ("r156_z", "r162_z"),
   ("r157_value", "r163_value"),
   ("r157_z", "r163_z"),
   ("r158_value", "r164_value"),
   ("r158_z", "r164_z"),
   ("r159_value", "r165_value"),
   ("r159_z", "r165_z"),
   ("r160_value", "r166_value"),
   ("r160_z", "r166_z"),
   ("r161_value", "r167_value"),
   ("r161_z", "r167_z"),
   ("r162_value", "r168_value"),
   ("r162_z", "r168_z"),
   ("r163_value", "r169_value"),
   ("r163_z", "r169_z"),
   ("r164_lane", "r170_lane"),
   ("r164_value", "r170_value"),
   ("r164_z", "r170_z"),
   ("r165_value", "r171_value"),
   ("r165_z", "r171_z"),
   ("r166_value", "r172_value"),
   ("r166_z", "r172_z"),
   ("r167_value", "r173_value"),
   ("r167_z", "r173_z"),
   ("r168_value", "r174_value"),
   ("r168_z", "r174_z"),
   ("r169_value", "r175_value"),
   ("r169_z", "r175_z"),
   ("r170_lane", "r164_lane"),
   ("r170_value", "r176_value"),
   ("r170_z", "r176_z"),
   ("r171_value", "r177_value"),
   ("r171_z", "r177_z"),
   ("r172_value", "r178_value"),
   ("r172_z", "r178_z"),
   ("r173_value", "r179_value"),
   ("r173_z", "r179_z"),
   ("r174_value", "r180_value"),
   ("r174_z", "r180_z"),
   ("r175_col", "r181_col"),
   ("r175_lane", "r181_lane"),
   ("r175_left", "r181_left"),
   ("r175_right", "r181_right"),
   ("r175_row", "r181_row"),
   ("r175_value", "r181_value"),
   ("r175_z", "r133_z"),
   ("r176_col", "r182_col"),
   ("r176_lane", "r182_lane"),
   ("r176_left", "r182_left"),
   ("r176_right", "r182_right"),
   ("r176_row", "r182_row"),
   ("r176_value", "r182_value"),
   ("r176_z", "r134_z"),
   ("r177_value", "r183_value"),
   ("r177_z", "r183_z"),
   ("r178_value", "r184_value"),
   ("r178_z", "r184_z"),
   ("r179_value", "r185_value"),
   ("r179_z", "r185_z"),
   ("r180_value", "r186_value"),
   ("r180_z", "r186_z"),
   ("r181_col", "r175_col"),
   ("r181_lane", "r187_lane"),
   ("r181_left", "r175_left"),
   ("r181_right", "r175_right"),
   ("r181_row", "r175_row"),
   ("r181_value", "r187_value"),
   ("r181_z", "r187_z"),
   ("r182_col", "r176_col"),
   ("r182_lane", "r176_lane"),
   ("r182_left", "r176_left"),
   ("r182_right", "r176_right"),
   ("r182_row", "r176_row"),
   ("r182_value", "r188_value"),
   ("r182_z", "r188_z"),
   ("r183_value", "r189_value"),
   ("r183_z", "r189_z"),
   ("r184_value", "r190_value"),
   ("r184_z", "r190_z"),
   ("r185_value", "r191_value"),
   ("r185_z", "r191_z"),
   ("r186_value", "r192_value"),
   ("r186_z", "r192_z"),
   ("r187_lane", "r175_lane"),
   ("r187_value", "r193_value"),
   ("r187_z", "r193_z"),
   ("r188_value", "r194_value"),
   ("r188_z", "r194_z"),
   ("r189_value", "r195_value"),
   ("r189_z", "r195_z"),
   ("r190_value", "r196_value"),
   ("r190_z", "r196_z"),
   ("r191_col", "r197_col"),
   ("r191_lane", "r197_lane"),
   ("r191_left", "r197_left"),
   ("r191_right", "r197_right"),
   ("r191_row", "r197_row"),
   ("r191_value", "r197_value"),
   ("r191_z", "r143_z"),
   ("r192_value", "r198_value"),
   ("r192_z", "r198_z"),
   ("r193_value", "r133_value"),
   ("r193_z", "r181_z"),
   ("r194_value", "r134_value"),
   ("r194_z", "r182_z"),
   ("r195_value", "r135_value"),
   ("r195_z", "r135_z"),
   ("r196_value", "r136_value"),
   ("r196_z", "r142_z"),
   ("r197_col", "r191_col"),
   ("r197_lane", "r191_lane"),
   ("r197_left", "r191_left"),
   ("r197_right", "r191_right"),
   ("r197_row", "r191_row"),
   ("r197_value", "r137_value"),
   ("r198_value", "r132_value"),
   ("r198_z", "r132_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_14", "candidate_vadd_16"),
   ("candidate_vadd_15", "candidate_vadd_17"),
   ("candidate_vadd_16", "candidate_vadd_18"),
   ("candidate_vadd_17", "candidate_vadd_19"),
   ("candidate_vadd_18", "candidate_vadd_20"),
   ("candidate_vadd_19", "candidate_vadd_21"),
   ("candidate_vadd_20", "candidate_vadd_22"),
   ("candidate_vadd_21", "candidate_vadd_23"),
   ("candidate_vadd_22", "candidate_vadd_24"),
   ("candidate_vadd_23", "candidate_vadd_25"),
   ("candidate_vadd_24", "candidate_vadd_14"),
   ("candidate_vadd_25", "candidate_vadd_15"),
   ("candidate_vcat_11", "candidate_vcat_15"),
   ("candidate_vcat_12", "candidate_vcat_16"),
   ("candidate_vcat_13", "candidate_vcat_9"),
   ("candidate_vcat_15", "candidate_vcat_7"),
   ("candidate_vcat_16", "candidate_vcat_8"),
   ("candidate_vcat_7", "candidate_vcat_11"),
   ("candidate_vcat_8", "candidate_vcat_12"),
   ("candidate_vcat_9", "candidate_vcat_13"),
   ("candidate_vmul_33", "candidate_vmul_36"),
   ("candidate_vmul_34", "candidate_vmul_37"),
   ("candidate_vmul_35", "candidate_vmul_38"),
   ("candidate_vmul_36", "candidate_vmul_39"),
   ("candidate_vmul_37", "candidate_vmul_40"),
   ("candidate_vmul_38", "candidate_vmul_41"),
   ("candidate_vmul_39", "candidate_vmul_42"),
   ("candidate_vmul_40", "candidate_vmul_43"),
   ("candidate_vmul_41", "candidate_vmul_44"),
   ("candidate_vmul_42", "candidate_vmul_45"),
   ("candidate_vmul_43", "candidate_vmul_46"),
   ("candidate_vmul_44", "candidate_vmul_47"),
   ("candidate_vmul_45", "candidate_vmul_48"),
   ("candidate_vmul_46", "candidate_vmul_49"),
   ("candidate_vmul_47", "candidate_vmul_50"),
   ("candidate_vmul_48", "candidate_vmul_51"),
   ("candidate_vmul_49", "candidate_vmul_52"),
   ("candidate_vmul_50", "candidate_vmul_53"),
   ("candidate_vmul_51", "candidate_vmul_54"),
   ("candidate_vmul_52", "candidate_vmul_55"),
   ("candidate_vmul_53", "candidate_vmul_56"),
   ("candidate_vmul_54", "candidate_vmul_57"),
   ("candidate_vmul_55", "candidate_vmul_34"),
   ("candidate_vmul_56", "candidate_vmul_35"),
   ("candidate_vmul_57", "candidate_vmul_33"),
   ("candidate_vneg", "candidate_vneg_2"),
   ("candidate_vneg_1", "candidate_vneg_3"),
   ("candidate_vneg_2", "candidate_vneg"),
   ("candidate_vneg_3", "candidate_vneg_1"),
   ("candidate_vsum_3", "candidate_vsum_5"),
   ("candidate_vsum_4", "candidate_vsum_6"),
   ("candidate_vsum_5", "candidate_vsum_7"),
   ("candidate_vsum_6", "candidate_vsum_4"),
   ("candidate_vsum_7", "candidate_vsum_3"),
   ("candidate_vto_copy_16", "candidate_vto_copy_18"),
   ("candidate_vto_copy_18", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_16"),
   ("candidate_vto_copy_41", "candidate_vto_copy_47"),
   ("candidate_vto_copy_42", "candidate_vto_copy_48"),
   ("candidate_vto_copy_43", "candidate_vto_copy_49"),
   ("candidate_vto_copy_47", "candidate_vto_copy_41"),
   ("candidate_vto_copy_48", "candidate_vto_copy_42"),
   ("candidate_vto_copy_49", "candidate_vto_copy_56"),
   ("candidate_vto_copy_50", "candidate_vto_copy_57"),
   ("candidate_vto_copy_51", "candidate_vto_copy_58"),
   ("candidate_vto_copy_52", "candidate_vto_copy_61"),
   ("candidate_vto_copy_53", "candidate_vto_copy_62"),
   ("candidate_vto_copy_54", "candidate_vto_copy_63"),
   ("candidate_vto_copy_55", "candidate_vto_copy_64"),
   ("candidate_vto_copy_56", "candidate_vto_copy_43"),
   ("candidate_vto_copy_57", "candidate_vto_copy_50"),
   ("candidate_vto_copy_58", "candidate_vto_copy_51"),
   ("candidate_vto_copy_61", "candidate_vto_copy_52"),
   ("candidate_vto_copy_62", "candidate_vto_copy_53"),
   ("candidate_vto_copy_63", "candidate_vto_copy_54"),
   ("candidate_vto_copy_64", "candidate_vto_copy_55")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_dx.WitnessBounds.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vadd_15", "candidate_vadd_16", "candidate_vadd_17",
   "candidate_vadd_18", "candidate_vadd_19", "candidate_vadd_20", "candidate_vadd_21",
   "candidate_vadd_22", "candidate_vadd_23", "candidate_vbmm_20", "candidate_vbmm_21",
   "candidate_vcat_11", "candidate_vcat_12", "candidate_vcat_7", "candidate_vcat_8",
   "candidate_vcat_9", "candidate_vdiv", "candidate_vdiv_1", "candidate_vmm_10",
   "candidate_vmm_11", "candidate_vmm_9", "candidate_vmul_33", "candidate_vmul_34",
   "candidate_vmul_35", "candidate_vmul_36", "candidate_vmul_37", "candidate_vmul_38",
   "candidate_vmul_39", "candidate_vmul_40", "candidate_vmul_41", "candidate_vmul_42",
   "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45", "candidate_vmul_46",
   "candidate_vmul_47", "candidate_vmul_48", "candidate_vmul_49", "candidate_vmul_50",
   "candidate_vmul_51", "candidate_vmul_52", "candidate_vmul_53", "candidate_vmul_54",
   "candidate_vneg", "candidate_vneg_1", "candidate_vpow_3", "candidate_vpow_4",
   "candidate_vpow_5", "candidate_vpow_6", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3",
   "candidate_vsum_3", "candidate_vsum_4", "candidate_vsum_5", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_16", "candidate_vto_copy_18", "candidate_vto_copy_2",
   "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_41", "candidate_vto_copy_42",
   "candidate_vto_copy_43", "candidate_vto_copy_49", "candidate_vto_copy_5", "candidate_vto_copy_50",
   "candidate_vto_copy_51", "candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vto_copy_54",
   "candidate_vto_copy_55", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateTailSource
