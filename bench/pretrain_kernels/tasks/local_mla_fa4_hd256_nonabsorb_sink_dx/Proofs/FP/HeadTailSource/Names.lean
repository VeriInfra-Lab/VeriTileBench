import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.HeadTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r103_lane", "r111_lane"),
   ("r103_value", "r111_value"),
   ("r103_z", "r111_z"),
   ("r104_col", "r112_col"),
   ("r104_group", "r112_group"),
   ("r104_lane", "r112_lane"),
   ("r104_left", "r112_left"),
   ("r104_right", "r112_right"),
   ("r104_row", "r112_row"),
   ("r104_value", "r112_value"),
   ("r105_col", "r113_col"),
   ("r105_group", "r113_group"),
   ("r105_lane", "r113_lane"),
   ("r105_left", "r113_left"),
   ("r105_right", "r113_right"),
   ("r105_row", "r113_row"),
   ("r105_value", "r113_value"),
   ("r106_value", "r114_value"),
   ("r106_z", "r114_z"),
   ("r107_value", "r115_value"),
   ("r107_z", "r115_z"),
   ("r108_value", "r116_value"),
   ("r108_z", "r116_z"),
   ("r109_value", "r117_value"),
   ("r109_z", "r117_z"),
   ("r110_value", "r118_value"),
   ("r110_z", "r118_z"),
   ("r111_lane", "r103_lane"),
   ("r111_value", "r119_value"),
   ("r111_z", "r119_z"),
   ("r112_col", "r104_col"),
   ("r112_group", "r104_group"),
   ("r112_lane", "r104_lane"),
   ("r112_left", "r104_left"),
   ("r112_right", "r104_right"),
   ("r112_row", "r104_row"),
   ("r112_value", "r120_value"),
   ("r112_z", "r120_z"),
   ("r113_col", "r105_col"),
   ("r113_group", "r105_group"),
   ("r113_lane", "r105_lane"),
   ("r113_left", "r105_left"),
   ("r113_right", "r105_right"),
   ("r113_row", "r105_row"),
   ("r113_value", "r121_value"),
   ("r113_z", "r121_z"),
   ("r114_value", "r122_value"),
   ("r114_z", "r122_z"),
   ("r115_value", "r123_value"),
   ("r115_z", "r123_z"),
   ("r116_value", "r124_value"),
   ("r116_z", "r124_z"),
   ("r117_value", "r125_value"),
   ("r117_z", "r125_z"),
   ("r118_value", "r126_value"),
   ("r118_z", "r126_z"),
   ("r119_value", "r127_value"),
   ("r119_z", "r127_z"),
   ("r120_value", "r128_value"),
   ("r120_z", "r128_z"),
   ("r121_value", "r129_value"),
   ("r121_z", "r129_z"),
   ("r122_value", "r130_value"),
   ("r122_z", "r130_z"),
   ("r123_value", "r131_value"),
   ("r123_z", "r131_z"),
   ("r124_value", "r132_value"),
   ("r124_z", "r132_z"),
   ("r125_value", "r133_value"),
   ("r125_z", "r133_z"),
   ("r126_value", "r134_value"),
   ("r126_z", "r134_z"),
   ("r127_value", "r135_value"),
   ("r127_z", "r135_z"),
   ("r128_value", "r136_value"),
   ("r128_z", "r136_z"),
   ("r129_value", "r137_value"),
   ("r129_z", "r137_z"),
   ("r130_value", "r138_value"),
   ("r130_z", "r138_z"),
   ("r131_value", "r139_value"),
   ("r131_z", "r139_z"),
   ("r132_value", "r140_value"),
   ("r132_z", "r140_z"),
   ("r133_lane", "r141_lane"),
   ("r133_value", "r141_value"),
   ("r133_z", "r141_z"),
   ("r134_value", "r142_value"),
   ("r134_z", "r142_z"),
   ("r135_value", "r143_value"),
   ("r135_z", "r143_z"),
   ("r136_value", "r144_value"),
   ("r136_z", "r144_z"),
   ("r137_value", "r145_value"),
   ("r137_z", "r145_z"),
   ("r138_value", "r146_value"),
   ("r138_z", "r146_z"),
   ("r139_value", "r147_value"),
   ("r139_z", "r147_z"),
   ("r140_value", "r148_value"),
   ("r140_z", "r148_z"),
   ("r141_lane", "r133_lane"),
   ("r141_value", "r149_value"),
   ("r141_z", "r149_z"),
   ("r142_value", "r150_value"),
   ("r142_z", "r150_z"),
   ("r143_value", "r151_value"),
   ("r143_z", "r151_z"),
   ("r144_col", "r152_col"),
   ("r144_lane", "r152_lane"),
   ("r144_left", "r152_left"),
   ("r144_right", "r152_right"),
   ("r144_row", "r152_row"),
   ("r144_value", "r152_value"),
   ("r144_z", "r112_z"),
   ("r145_col", "r153_col"),
   ("r145_lane", "r153_lane"),
   ("r145_left", "r153_left"),
   ("r145_right", "r153_right"),
   ("r145_row", "r153_row"),
   ("r145_value", "r153_value"),
   ("r145_z", "r113_z"),
   ("r146_value", "r154_value"),
   ("r146_z", "r154_z"),
   ("r147_value", "r155_value"),
   ("r147_z", "r155_z"),
   ("r148_value", "r156_value"),
   ("r148_z", "r156_z"),
   ("r149_value", "r157_value"),
   ("r149_z", "r157_z"),
   ("r150_lane", "r158_lane"),
   ("r150_value", "r158_value"),
   ("r150_z", "r158_z"),
   ("r151_value", "r159_value"),
   ("r151_z", "r159_z"),
   ("r152_col", "r144_col"),
   ("r152_lane", "r144_lane"),
   ("r152_left", "r144_left"),
   ("r152_right", "r144_right"),
   ("r152_row", "r144_row"),
   ("r152_value", "r160_value"),
   ("r152_z", "r160_z"),
   ("r153_col", "r145_col"),
   ("r153_lane", "r145_lane"),
   ("r153_left", "r145_left"),
   ("r153_right", "r145_right"),
   ("r153_row", "r145_row"),
   ("r153_value", "r161_value"),
   ("r153_z", "r161_z"),
   ("r154_value", "r162_value"),
   ("r154_z", "r162_z"),
   ("r155_value", "r163_value"),
   ("r155_z", "r163_z"),
   ("r156_value", "r164_value"),
   ("r156_z", "r164_z"),
   ("r157_value", "r165_value"),
   ("r157_z", "r165_z"),
   ("r158_lane", "r150_lane"),
   ("r158_value", "r166_value"),
   ("r158_z", "r166_z"),
   ("r159_value", "r167_value"),
   ("r159_z", "r167_z"),
   ("r160_col", "r168_col"),
   ("r160_lane", "r168_lane"),
   ("r160_left", "r168_left"),
   ("r160_right", "r168_right"),
   ("r160_row", "r168_row"),
   ("r160_value", "r168_value"),
   ("r160_z", "r152_z"),
   ("r161_value", "r169_value"),
   ("r161_z", "r169_z"),
   ("r162_value", "r106_value"),
   ("r162_z", "r106_z"),
   ("r163_value", "r107_value"),
   ("r163_z", "r107_z"),
   ("r164_value", "r108_value"),
   ("r164_z", "r108_z"),
   ("r165_value", "r109_value"),
   ("r165_z", "r109_z"),
   ("r166_value", "r110_value"),
   ("r166_z", "r110_z"),
   ("r167_value", "r103_value"),
   ("r167_z", "r103_z"),
   ("r168_col", "r160_col"),
   ("r168_lane", "r160_lane"),
   ("r168_left", "r160_left"),
   ("r168_right", "r160_right"),
   ("r168_row", "r160_row"),
   ("r168_value", "r104_value"),
   ("r169_value", "r105_value"),
   ("r169_z", "r153_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vcat_5", "candidate_vcat_7"),
   ("candidate_vcat_6", "candidate_vcat_8"),
   ("candidate_vcat_7", "candidate_vcat_5"),
   ("candidate_vcat_8", "candidate_vcat_6"),
   ("candidate_vmul_23", "candidate_vmul_24"),
   ("candidate_vmul_24", "candidate_vmul_25"),
   ("candidate_vmul_25", "candidate_vmul_26"),
   ("candidate_vmul_26", "candidate_vmul_27"),
   ("candidate_vmul_27", "candidate_vmul_28"),
   ("candidate_vmul_28", "candidate_vmul_29"),
   ("candidate_vmul_29", "candidate_vmul_30"),
   ("candidate_vmul_30", "candidate_vmul_31"),
   ("candidate_vmul_31", "candidate_vmul_32"),
   ("candidate_vmul_32", "candidate_vmul_33"),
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
   ("candidate_vmul_45", "candidate_vmul_23"),
   ("candidate_vslice_backward_10", "candidate_vslice_backward_6"),
   ("candidate_vslice_backward_11", "candidate_vslice_backward_7"),
   ("candidate_vslice_backward_6", "candidate_vslice_backward_8"),
   ("candidate_vslice_backward_7", "candidate_vslice_backward_9"),
   ("candidate_vslice_backward_8", "candidate_vslice_backward_10"),
   ("candidate_vslice_backward_9", "candidate_vslice_backward_11"),
   ("candidate_vto_copy_16", "candidate_vto_copy_18"),
   ("candidate_vto_copy_18", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_16"),
   ("candidate_vto_copy_32", "candidate_vto_copy_36"),
   ("candidate_vto_copy_33", "candidate_vto_copy_37"),
   ("candidate_vto_copy_34", "candidate_vto_copy_38"),
   ("candidate_vto_copy_35", "candidate_vto_copy_39"),
   ("candidate_vto_copy_36", "candidate_vto_copy_32"),
   ("candidate_vto_copy_37", "candidate_vto_copy_33"),
   ("candidate_vto_copy_38", "candidate_vto_copy_34"),
   ("candidate_vto_copy_39", "candidate_vto_copy_35")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_12", "candidate_vadd_13",
   "candidate_vadd_14", "candidate_vadd_15", "candidate_vadd_16", "candidate_vadd_17",
   "candidate_vadd_18", "candidate_vadd_19", "candidate_vadd_20", "candidate_vadd_8",
   "candidate_vadd_9", "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vcat_5",
   "candidate_vcat_6", "candidate_vdiv", "candidate_vdiv_1", "candidate_vmm_5",
   "candidate_vmm_6", "candidate_vmm_7", "candidate_vmul_23", "candidate_vmul_24",
   "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_27", "candidate_vmul_28",
   "candidate_vmul_29", "candidate_vmul_30", "candidate_vmul_31", "candidate_vmul_32",
   "candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_35", "candidate_vmul_36",
   "candidate_vmul_37", "candidate_vmul_38", "candidate_vmul_39", "candidate_vmul_40",
   "candidate_vmul_41", "candidate_vmul_42", "candidate_vmul_43", "candidate_vmul_44",
   "candidate_vneg", "candidate_vneg_1", "candidate_vpow_3", "candidate_vpow_4",
   "candidate_vpow_5", "candidate_vpow_6", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vselect_backward", "candidate_vslice_backward_6", "candidate_vslice_backward_7", "candidate_vslice_backward_8",
   "candidate_vslice_backward_9", "candidate_vsum_1", "candidate_vsum_2", "candidate_vsum_3",
   "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_16", "candidate_vto_copy_18",
   "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_32", "candidate_vto_copy_33",
   "candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vto_copy_4", "candidate_vto_copy_5",
   "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.HeadTailSource
