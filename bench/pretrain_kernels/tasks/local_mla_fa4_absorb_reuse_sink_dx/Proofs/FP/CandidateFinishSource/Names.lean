import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateFinishSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r135_lane", "r151_lane"),
   ("r135_value", "r151_value"),
   ("r135_z", "r151_z"),
   ("r136_col", "r152_col"),
   ("r136_group", "r152_group"),
   ("r136_lane", "r152_lane"),
   ("r136_left", "r152_left"),
   ("r136_right", "r152_right"),
   ("r136_row", "r152_row"),
   ("r136_value", "r152_value"),
   ("r137_col", "r153_col"),
   ("r137_group", "r153_group"),
   ("r137_lane", "r153_lane"),
   ("r137_left", "r153_left"),
   ("r137_right", "r153_right"),
   ("r137_row", "r153_row"),
   ("r137_value", "r153_value"),
   ("r138_value", "r154_value"),
   ("r138_z", "r154_z"),
   ("r139_value", "r155_value"),
   ("r139_z", "r155_z"),
   ("r140_value", "r156_value"),
   ("r140_z", "r156_z"),
   ("r141_value", "r157_value"),
   ("r141_z", "r157_z"),
   ("r142_value", "r158_value"),
   ("r142_z", "r158_z"),
   ("r143_value", "r159_value"),
   ("r143_z", "r159_z"),
   ("r144_value", "r160_value"),
   ("r144_z", "r160_z"),
   ("r145_value", "r161_value"),
   ("r145_z", "r161_z"),
   ("r146_value", "r162_value"),
   ("r146_z", "r162_z"),
   ("r147_value", "r163_value"),
   ("r147_z", "r163_z"),
   ("r148_value", "r164_value"),
   ("r148_z", "r164_z"),
   ("r149_value", "r165_value"),
   ("r149_z", "r165_z"),
   ("r150_value", "r166_value"),
   ("r150_z", "r166_z"),
   ("r151_lane", "r135_lane"),
   ("r151_value", "r167_value"),
   ("r151_z", "r167_z"),
   ("r152_col", "r136_col"),
   ("r152_group", "r136_group"),
   ("r152_lane", "r136_lane"),
   ("r152_left", "r136_left"),
   ("r152_right", "r136_right"),
   ("r152_row", "r136_row"),
   ("r152_value", "r168_value"),
   ("r152_z", "r168_z"),
   ("r153_col", "r137_col"),
   ("r153_group", "r137_group"),
   ("r153_lane", "r137_lane"),
   ("r153_left", "r137_left"),
   ("r153_right", "r137_right"),
   ("r153_row", "r137_row"),
   ("r153_value", "r169_value"),
   ("r153_z", "r169_z"),
   ("r154_value", "r170_value"),
   ("r154_z", "r170_z"),
   ("r155_value", "r171_value"),
   ("r155_z", "r171_z"),
   ("r156_value", "r172_value"),
   ("r156_z", "r172_z"),
   ("r157_value", "r173_value"),
   ("r157_z", "r173_z"),
   ("r158_value", "r174_value"),
   ("r158_z", "r174_z"),
   ("r159_value", "r175_value"),
   ("r159_z", "r175_z"),
   ("r160_value", "r176_value"),
   ("r160_z", "r176_z"),
   ("r161_value", "r177_value"),
   ("r161_z", "r177_z"),
   ("r162_value", "r178_value"),
   ("r162_z", "r178_z"),
   ("r163_value", "r179_value"),
   ("r163_z", "r179_z"),
   ("r164_lane", "r180_lane"),
   ("r164_value", "r180_value"),
   ("r164_z", "r180_z"),
   ("r165_value", "r181_value"),
   ("r165_z", "r181_z"),
   ("r166_value", "r182_value"),
   ("r166_z", "r182_z"),
   ("r167_value", "r183_value"),
   ("r167_z", "r183_z"),
   ("r168_value", "r184_value"),
   ("r168_z", "r184_z"),
   ("r169_value", "r185_value"),
   ("r169_z", "r185_z"),
   ("r170_value", "r186_value"),
   ("r170_z", "r186_z"),
   ("r171_value", "r187_value"),
   ("r171_z", "r187_z"),
   ("r172_value", "r188_value"),
   ("r172_z", "r188_z"),
   ("r173_value", "r189_value"),
   ("r173_z", "r189_z"),
   ("r174_value", "r190_value"),
   ("r174_z", "r190_z"),
   ("r175_col", "r191_col"),
   ("r175_lane", "r191_lane"),
   ("r175_left", "r191_left"),
   ("r175_right", "r191_right"),
   ("r175_row", "r191_row"),
   ("r175_value", "r191_value"),
   ("r175_z", "r143_z"),
   ("r176_col", "r192_col"),
   ("r176_lane", "r192_lane"),
   ("r176_left", "r192_left"),
   ("r176_right", "r192_right"),
   ("r176_row", "r192_row"),
   ("r176_value", "r192_value"),
   ("r176_z", "r144_z"),
   ("r177_value", "r193_value"),
   ("r177_z", "r193_z"),
   ("r178_value", "r194_value"),
   ("r178_z", "r194_z"),
   ("r179_value", "r195_value"),
   ("r179_z", "r195_z"),
   ("r180_lane", "r164_lane"),
   ("r180_value", "r196_value"),
   ("r180_z", "r196_z"),
   ("r181_lane", "r197_lane"),
   ("r181_value", "r197_value"),
   ("r181_z", "r197_z"),
   ("r182_value", "r198_value"),
   ("r182_z", "r198_z"),
   ("r183_value", "r199_value"),
   ("r183_z", "r199_z"),
   ("r184_value", "r200_value"),
   ("r184_z", "r200_z"),
   ("r185_value", "r201_value"),
   ("r185_z", "r201_z"),
   ("r186_value", "r202_value"),
   ("r186_z", "r202_z"),
   ("r187_value", "r203_value"),
   ("r187_z", "r203_z"),
   ("r188_value", "r204_value"),
   ("r188_z", "r204_z"),
   ("r189_value", "r205_value"),
   ("r189_z", "r205_z"),
   ("r190_value", "r206_value"),
   ("r190_z", "r206_z"),
   ("r191_col", "r207_col"),
   ("r191_lane", "r207_lane"),
   ("r191_left", "r207_left"),
   ("r191_right", "r207_right"),
   ("r191_row", "r207_row"),
   ("r191_value", "r207_value"),
   ("r192_col", "r176_col"),
   ("r192_lane", "r176_lane"),
   ("r192_left", "r176_left"),
   ("r192_right", "r176_right"),
   ("r192_row", "r176_row"),
   ("r192_value", "r208_value"),
   ("r192_z", "r208_z"),
   ("r193_value", "r145_value"),
   ("r193_z", "r145_z"),
   ("r194_value", "r146_value"),
   ("r194_z", "r146_z"),
   ("r195_value", "r147_value"),
   ("r195_z", "r147_z"),
   ("r196_value", "r148_value"),
   ("r196_z", "r148_z"),
   ("r197_lane", "r181_lane"),
   ("r197_value", "r149_value"),
   ("r197_z", "r149_z"),
   ("r198_value", "r150_value"),
   ("r198_z", "r150_z"),
   ("r199_value", "r135_value"),
   ("r199_z", "r135_z"),
   ("r200_value", "r136_value"),
   ("r200_z", "r152_z"),
   ("r201_value", "r137_value"),
   ("r201_z", "r153_z"),
   ("r202_value", "r138_value"),
   ("r202_z", "r138_z"),
   ("r203_value", "r139_value"),
   ("r203_z", "r139_z"),
   ("r204_value", "r140_value"),
   ("r204_z", "r140_z"),
   ("r205_value", "r141_value"),
   ("r205_z", "r141_z"),
   ("r206_value", "r142_value"),
   ("r206_z", "r142_z"),
   ("r207_col", "r175_col"),
   ("r207_lane", "r175_lane"),
   ("r207_left", "r175_left"),
   ("r207_right", "r175_right"),
   ("r207_row", "r175_row"),
   ("r207_value", "r143_value"),
   ("r208_value", "r144_value"),
   ("r208_z", "r192_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_16", "candidate_vbmm_20"),
   ("candidate_vbmm_17", "candidate_vbmm_21"),
   ("candidate_vbmm_20", "candidate_vbmm_16"),
   ("candidate_vbmm_21", "candidate_vbmm_17"),
   ("candidate_vcat_10", "candidate_vcat_7"),
   ("candidate_vcat_11", "candidate_vcat_12"),
   ("candidate_vcat_12", "candidate_vcat_13"),
   ("candidate_vcat_13", "candidate_vcat_11"),
   ("candidate_vcat_7", "candidate_vcat_8"),
   ("candidate_vcat_8", "candidate_vcat_9"),
   ("candidate_vcat_9", "candidate_vcat_10"),
   ("candidate_vmul_33", "candidate_vmul_34"),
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
   ("candidate_vmul_55", "candidate_vmul_33"),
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
   ("candidate_vto_copy_52", "candidate_vto_copy_53"),
   ("candidate_vto_copy_53", "candidate_vto_copy_54"),
   ("candidate_vto_copy_54", "candidate_vto_copy_55"),
   ("candidate_vto_copy_55", "candidate_vto_copy_56"),
   ("candidate_vto_copy_56", "candidate_vto_copy_52")]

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
   "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_52",
   "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateFinishSource
