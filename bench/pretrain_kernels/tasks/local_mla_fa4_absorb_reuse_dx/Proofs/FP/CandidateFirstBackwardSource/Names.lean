import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateFirstBackwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r110_value"),
   ("r100_z", "r110_z"),
   ("r101_col", "r111_col"),
   ("r101_group", "r111_group"),
   ("r101_lane", "r111_lane"),
   ("r101_left", "r111_left"),
   ("r101_right", "r111_right"),
   ("r101_row", "r111_row"),
   ("r101_value", "r111_value"),
   ("r101_z", "r81_z"),
   ("r102_value", "r112_value"),
   ("r102_z", "r112_z"),
   ("r103_value", "r113_value"),
   ("r103_z", "r113_z"),
   ("r104_col", "r114_col"),
   ("r104_group", "r114_group"),
   ("r104_lane", "r114_lane"),
   ("r104_left", "r114_left"),
   ("r104_right", "r114_right"),
   ("r104_row", "r114_row"),
   ("r104_value", "r114_value"),
   ("r104_z", "r94_z"),
   ("r105_col", "r85_col"),
   ("r105_group", "r85_group"),
   ("r105_lane", "r85_lane"),
   ("r105_left", "r85_left"),
   ("r105_right", "r85_right"),
   ("r105_row", "r85_row"),
   ("r105_value", "r115_value"),
   ("r105_z", "r115_z"),
   ("r106_value", "r86_value"),
   ("r106_z", "r86_z"),
   ("r107_value", "r87_value"),
   ("r107_z", "r87_z"),
   ("r108_col", "r98_col"),
   ("r108_group", "r98_group"),
   ("r108_lane", "r98_lane"),
   ("r108_left", "r98_left"),
   ("r108_right", "r98_right"),
   ("r108_row", "r98_row"),
   ("r108_value", "r88_value"),
   ("r109_value", "r89_value"),
   ("r109_z", "r89_z"),
   ("r110_value", "r80_value"),
   ("r110_z", "r80_z"),
   ("r111_col", "r101_col"),
   ("r111_group", "r101_group"),
   ("r111_lane", "r101_lane"),
   ("r111_left", "r101_left"),
   ("r111_right", "r101_right"),
   ("r111_row", "r101_row"),
   ("r111_value", "r81_value"),
   ("r112_value", "r82_value"),
   ("r112_z", "r82_z"),
   ("r113_value", "r83_value"),
   ("r113_z", "r83_z"),
   ("r114_col", "r104_col"),
   ("r114_group", "r104_group"),
   ("r114_lane", "r94_lane"),
   ("r114_left", "r104_left"),
   ("r114_right", "r104_right"),
   ("r114_row", "r104_row"),
   ("r114_value", "r94_value"),
   ("r115_value", "r85_value"),
   ("r115_z", "r105_z"),
   ("r80_value", "r90_value"),
   ("r80_z", "r90_z"),
   ("r81_value", "r91_value"),
   ("r81_z", "r91_z"),
   ("r82_value", "r92_value"),
   ("r82_z", "r92_z"),
   ("r83_value", "r93_value"),
   ("r83_z", "r93_z"),
   ("r85_col", "r95_col"),
   ("r85_group", "r95_group"),
   ("r85_lane", "r95_lane"),
   ("r85_left", "r95_left"),
   ("r85_right", "r95_right"),
   ("r85_row", "r95_row"),
   ("r85_value", "r95_value"),
   ("r86_value", "r96_value"),
   ("r86_z", "r96_z"),
   ("r87_value", "r97_value"),
   ("r87_z", "r97_z"),
   ("r88_value", "r98_value"),
   ("r88_z", "r98_z"),
   ("r89_value", "r99_value"),
   ("r89_z", "r99_z"),
   ("r90_value", "r100_value"),
   ("r90_z", "r100_z"),
   ("r91_value", "r101_value"),
   ("r91_z", "r101_z"),
   ("r92_value", "r102_value"),
   ("r92_z", "r102_z"),
   ("r93_value", "r103_value"),
   ("r93_z", "r103_z"),
   ("r94_lane", "r104_lane"),
   ("r94_value", "r104_value"),
   ("r94_z", "r104_z"),
   ("r95_col", "r105_col"),
   ("r95_group", "r105_group"),
   ("r95_lane", "r105_lane"),
   ("r95_left", "r105_left"),
   ("r95_right", "r105_right"),
   ("r95_row", "r105_row"),
   ("r95_value", "r105_value"),
   ("r96_value", "r106_value"),
   ("r96_z", "r106_z"),
   ("r97_value", "r107_value"),
   ("r97_z", "r107_z"),
   ("r98_col", "r108_col"),
   ("r98_group", "r108_group"),
   ("r98_lane", "r108_lane"),
   ("r98_left", "r108_left"),
   ("r98_right", "r108_right"),
   ("r98_row", "r108_row"),
   ("r98_value", "r108_value"),
   ("r98_z", "r88_z"),
   ("r99_value", "r109_value"),
   ("r99_z", "r109_z")]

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
   ("candidate_vcat_3", "candidate_vcat_4"),
   ("candidate_vcat_4", "candidate_vcat_5"),
   ("candidate_vcat_5", "candidate_vcat_6"),
   ("candidate_vcat_6", "candidate_vcat_3"),
   ("candidate_vgt_2", "candidate_vgt_4"),
   ("candidate_vgt_4", "candidate_vgt_2"),
   ("candidate_vmasked_fill_4", "candidate_vmasked_fill_6"),
   ("candidate_vmasked_fill_6", "candidate_vmasked_fill_4"),
   ("candidate_vmul_21", "candidate_vmul_27"),
   ("candidate_vmul_22", "candidate_vmul_26"),
   ("candidate_vmul_23", "candidate_vmul_21"),
   ("candidate_vmul_24", "candidate_vmul_22"),
   ("candidate_vmul_25", "candidate_vmul_23"),
   ("candidate_vmul_26", "candidate_vmul_24"),
   ("candidate_vmul_27", "candidate_vmul_25"),
   ("candidate_vsub_4", "candidate_vsub_8"),
   ("candidate_vsub_5", "candidate_vsub_7"),
   ("candidate_vsub_6", "candidate_vsub_4"),
   ("candidate_vsub_7", "candidate_vsub_5"),
   ("candidate_vsub_8", "candidate_vsub_6"),
   ("candidate_vto_copy_30", "candidate_vto_copy_42"),
   ("candidate_vto_copy_31", "candidate_vto_copy_43"),
   ("candidate_vto_copy_32", "candidate_vto_copy_38"),
   ("candidate_vto_copy_33", "candidate_vto_copy_39"),
   ("candidate_vto_copy_34", "candidate_vto_copy_40"),
   ("candidate_vto_copy_35", "candidate_vto_copy_41"),
   ("candidate_vto_copy_36", "candidate_vto_copy_30"),
   ("candidate_vto_copy_37", "candidate_vto_copy_31"),
   ("candidate_vto_copy_38", "candidate_vto_copy_32"),
   ("candidate_vto_copy_39", "candidate_vto_copy_33"),
   ("candidate_vto_copy_40", "candidate_vto_copy_34"),
   ("candidate_vto_copy_41", "candidate_vto_copy_35"),
   ("candidate_vto_copy_42", "candidate_vto_copy_36"),
   ("candidate_vto_copy_43", "candidate_vto_copy_37")]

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
  ["candidate_vadd_12", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12",
   "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_5", "candidate_vcat_3",
   "candidate_vcat_4", "candidate_vcat_6", "candidate_vexp", "candidate_vgt_4",
   "candidate_vmasked_fill_6", "candidate_vmm_8", "candidate_vmul_23", "candidate_vmul_24",
   "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_27", "candidate_vsub_6",
   "candidate_vsub_7", "candidate_vsub_8", "candidate_vsum_1", "candidate_vto_copy_36",
   "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40",
   "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateFirstBackwardSource
