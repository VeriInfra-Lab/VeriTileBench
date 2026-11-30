import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseMidSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r116_value"),
   ("r100_z", "r116_z"),
   ("r101_col", "r117_col"),
   ("r101_group", "r117_group"),
   ("r101_lane", "r117_lane"),
   ("r101_left", "r117_left"),
   ("r101_right", "r117_right"),
   ("r101_row", "r117_row"),
   ("r101_value", "r117_value"),
   ("r102_value", "r118_value"),
   ("r102_z", "r118_z"),
   ("r103_value", "r119_value"),
   ("r103_z", "r119_z"),
   ("r104_col", "r120_col"),
   ("r104_group", "r120_group"),
   ("r104_lane", "r120_lane"),
   ("r104_left", "r120_left"),
   ("r104_right", "r120_right"),
   ("r104_row", "r120_row"),
   ("r104_value", "r120_value"),
   ("r104_z", "r88_z"),
   ("r105_value", "r121_value"),
   ("r105_z", "r121_z"),
   ("r106_value", "r122_value"),
   ("r106_z", "r122_z"),
   ("r107_value", "r123_value"),
   ("r107_z", "r123_z"),
   ("r108_value", "r124_value"),
   ("r108_z", "r124_z"),
   ("r109_value", "r125_value"),
   ("r109_z", "r125_z"),
   ("r110_lane", "r94_lane"),
   ("r110_value", "r94_value"),
   ("r110_z", "r94_z"),
   ("r111_col", "r95_col"),
   ("r111_group", "r95_group"),
   ("r111_lane", "r95_lane"),
   ("r111_left", "r95_left"),
   ("r111_right", "r95_right"),
   ("r111_row", "r95_row"),
   ("r111_value", "r95_value"),
   ("r112_value", "r80_value"),
   ("r112_z", "r80_z"),
   ("r113_value", "r81_value"),
   ("r113_z", "r81_z"),
   ("r114_col", "r98_col"),
   ("r114_group", "r98_group"),
   ("r114_lane", "r98_lane"),
   ("r114_left", "r98_left"),
   ("r114_right", "r98_right"),
   ("r114_row", "r98_row"),
   ("r114_value", "r82_value"),
   ("r115_value", "r83_value"),
   ("r115_z", "r83_z"),
   ("r116_value", "r100_value"),
   ("r116_z", "r100_z"),
   ("r117_col", "r85_col"),
   ("r117_group", "r85_group"),
   ("r117_lane", "r85_lane"),
   ("r117_left", "r85_left"),
   ("r117_right", "r85_right"),
   ("r117_row", "r85_row"),
   ("r117_value", "r85_value"),
   ("r118_value", "r86_value"),
   ("r118_z", "r86_z"),
   ("r119_value", "r87_value"),
   ("r119_z", "r87_z"),
   ("r120_col", "r104_col"),
   ("r120_group", "r104_group"),
   ("r120_lane", "r104_lane"),
   ("r120_left", "r104_left"),
   ("r120_right", "r104_right"),
   ("r120_row", "r104_row"),
   ("r120_value", "r88_value"),
   ("r121_value", "r89_value"),
   ("r121_z", "r89_z"),
   ("r122_value", "r90_value"),
   ("r122_z", "r90_z"),
   ("r123_value", "r91_value"),
   ("r123_z", "r91_z"),
   ("r124_value", "r92_value"),
   ("r124_z", "r92_z"),
   ("r125_value", "r93_value"),
   ("r125_z", "r93_z"),
   ("r80_value", "r96_value"),
   ("r80_z", "r96_z"),
   ("r81_value", "r97_value"),
   ("r81_z", "r97_z"),
   ("r82_value", "r98_value"),
   ("r82_z", "r98_z"),
   ("r83_value", "r99_value"),
   ("r83_z", "r99_z"),
   ("r85_col", "r101_col"),
   ("r85_group", "r101_group"),
   ("r85_lane", "r101_lane"),
   ("r85_left", "r101_left"),
   ("r85_right", "r101_right"),
   ("r85_row", "r101_row"),
   ("r85_value", "r101_value"),
   ("r86_value", "r102_value"),
   ("r86_z", "r102_z"),
   ("r87_value", "r103_value"),
   ("r87_z", "r103_z"),
   ("r88_value", "r104_value"),
   ("r88_z", "r104_z"),
   ("r89_value", "r105_value"),
   ("r89_z", "r105_z"),
   ("r90_value", "r106_value"),
   ("r90_z", "r106_z"),
   ("r91_value", "r107_value"),
   ("r91_z", "r107_z"),
   ("r92_value", "r108_value"),
   ("r92_z", "r108_z"),
   ("r93_value", "r109_value"),
   ("r93_z", "r109_z"),
   ("r94_lane", "r110_lane"),
   ("r94_value", "r110_value"),
   ("r94_z", "r110_z"),
   ("r95_col", "r111_col"),
   ("r95_group", "r111_group"),
   ("r95_lane", "r111_lane"),
   ("r95_left", "r111_left"),
   ("r95_right", "r111_right"),
   ("r95_row", "r111_row"),
   ("r95_value", "r111_value"),
   ("r96_value", "r112_value"),
   ("r96_z", "r112_z"),
   ("r97_value", "r113_value"),
   ("r97_z", "r113_z"),
   ("r98_col", "r114_col"),
   ("r98_group", "r114_group"),
   ("r98_lane", "r114_lane"),
   ("r98_left", "r114_left"),
   ("r98_right", "r114_right"),
   ("r98_row", "r114_row"),
   ("r98_value", "r114_value"),
   ("r98_z", "r82_z"),
   ("r99_value", "r115_value"),
   ("r99_z", "r115_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_10", "candidate_vadd_12"),
   ("candidate_vadd_12", "candidate_vadd_10"),
   ("candidate_vbmm_10", "candidate_vbmm_6"),
   ("candidate_vbmm_11", "candidate_vbmm_7"),
   ("candidate_vbmm_12", "candidate_vbmm_8"),
   ("candidate_vbmm_13", "candidate_vbmm_9"),
   ("candidate_vbmm_14", "candidate_vbmm_10"),
   ("candidate_vbmm_6", "candidate_vbmm_14"),
   ("candidate_vbmm_7", "candidate_vbmm_11"),
   ("candidate_vbmm_8", "candidate_vbmm_12"),
   ("candidate_vbmm_9", "candidate_vbmm_13"),
   ("candidate_vcat_3", "candidate_vcat_6"),
   ("candidate_vcat_4", "candidate_vcat_7"),
   ("candidate_vcat_5", "candidate_vcat_3"),
   ("candidate_vcat_6", "candidate_vcat_5"),
   ("candidate_vcat_7", "candidate_vcat_4"),
   ("candidate_vgt_2", "candidate_vgt_4"),
   ("candidate_vgt_4", "candidate_vgt_2"),
   ("candidate_vmasked_fill_4", "candidate_vmasked_fill_6"),
   ("candidate_vmasked_fill_6", "candidate_vmasked_fill_4"),
   ("candidate_vmul_22", "candidate_vmul_27"),
   ("candidate_vmul_23", "candidate_vmul_22"),
   ("candidate_vmul_24", "candidate_vmul_23"),
   ("candidate_vmul_25", "candidate_vmul_24"),
   ("candidate_vmul_26", "candidate_vmul_25"),
   ("candidate_vmul_27", "candidate_vmul_26"),
   ("candidate_vsub_4", "candidate_vsub_8"),
   ("candidate_vsub_5", "candidate_vsub_7"),
   ("candidate_vsub_6", "candidate_vsub_4"),
   ("candidate_vsub_7", "candidate_vsub_5"),
   ("candidate_vsub_8", "candidate_vsub_6"),
   ("candidate_vto_copy_34", "candidate_vto_copy_42"),
   ("candidate_vto_copy_35", "candidate_vto_copy_47"),
   ("candidate_vto_copy_36", "candidate_vto_copy_34"),
   ("candidate_vto_copy_37", "candidate_vto_copy_35"),
   ("candidate_vto_copy_38", "candidate_vto_copy_36"),
   ("candidate_vto_copy_39", "candidate_vto_copy_37"),
   ("candidate_vto_copy_40", "candidate_vto_copy_38"),
   ("candidate_vto_copy_41", "candidate_vto_copy_39"),
   ("candidate_vto_copy_42", "candidate_vto_copy_40"),
   ("candidate_vto_copy_43", "candidate_vto_copy_41"),
   ("candidate_vto_copy_44", "candidate_vto_copy_43"),
   ("candidate_vto_copy_45", "candidate_vto_copy_44"),
   ("candidate_vto_copy_46", "candidate_vto_copy_45"),
   ("candidate_vto_copy_47", "candidate_vto_copy_46")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_12", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12",
   "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_5", "candidate_vcat_3",
   "candidate_vcat_4", "candidate_vcat_6", "candidate_vexp", "candidate_vgt_4",
   "candidate_vmasked_fill_6", "candidate_vmm_8", "candidate_vmul_23", "candidate_vmul_24",
   "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_27", "candidate_vsub_6",
   "candidate_vsub_7", "candidate_vsub_8", "candidate_vsum_1", "candidate_vto_copy_36",
   "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40",
   "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43", "candidate_vto_copy_44",
   "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseMidSource
