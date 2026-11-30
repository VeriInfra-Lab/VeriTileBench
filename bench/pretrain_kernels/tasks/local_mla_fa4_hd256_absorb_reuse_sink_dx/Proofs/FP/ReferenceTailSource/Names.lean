import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r104_value"),
   ("r100_z", "r104_z"),
   ("r101_lane", "r97_lane"),
   ("r101_value", "r105_value"),
   ("r101_z", "r105_z"),
   ("r102_value", "r106_value"),
   ("r102_z", "r106_z"),
   ("r103_value", "r107_value"),
   ("r103_z", "r107_z"),
   ("r104_value", "r108_value"),
   ("r104_z", "r108_z"),
   ("r105_value", "r109_value"),
   ("r105_z", "r109_z"),
   ("r106_value", "r110_value"),
   ("r106_z", "r110_z"),
   ("r107_value", "r111_value"),
   ("r107_z", "r111_z"),
   ("r108_col", "r112_col"),
   ("r108_lane", "r112_lane"),
   ("r108_left", "r112_left"),
   ("r108_right", "r112_right"),
   ("r108_row", "r112_row"),
   ("r108_value", "r112_value"),
   ("r108_z", "r96_z"),
   ("r109_col", "r113_col"),
   ("r109_lane", "r113_lane"),
   ("r109_left", "r113_left"),
   ("r109_right", "r113_right"),
   ("r109_row", "r113_row"),
   ("r109_value", "r113_value"),
   ("r109_z", "r69_z"),
   ("r110_value", "r114_value"),
   ("r110_z", "r114_z"),
   ("r111_value", "r115_value"),
   ("r111_z", "r115_z"),
   ("r112_col", "r108_col"),
   ("r112_lane", "r108_lane"),
   ("r112_left", "r108_left"),
   ("r112_right", "r108_right"),
   ("r112_row", "r108_row"),
   ("r112_value", "r116_value"),
   ("r112_z", "r116_z"),
   ("r113_col", "r109_col"),
   ("r113_lane", "r109_lane"),
   ("r113_left", "r109_left"),
   ("r113_right", "r109_right"),
   ("r113_row", "r109_row"),
   ("r113_value", "r117_value"),
   ("r113_z", "r117_z"),
   ("r114_lane", "r118_lane"),
   ("r114_value", "r118_value"),
   ("r114_z", "r118_z"),
   ("r115_value", "r119_value"),
   ("r115_z", "r119_z"),
   ("r116_value", "r120_value"),
   ("r116_z", "r120_z"),
   ("r117_value", "r121_value"),
   ("r117_z", "r121_z"),
   ("r118_lane", "r114_lane"),
   ("r118_value", "r122_value"),
   ("r118_z", "r122_z"),
   ("r119_value", "r123_value"),
   ("r119_z", "r123_z"),
   ("r120_value", "r124_value"),
   ("r120_z", "r124_z"),
   ("r121_value", "r125_value"),
   ("r121_z", "r125_z"),
   ("r122_value", "r126_value"),
   ("r122_z", "r126_z"),
   ("r123_value", "r127_value"),
   ("r123_z", "r127_z"),
   ("r124_col", "r128_col"),
   ("r124_lane", "r128_lane"),
   ("r124_left", "r128_left"),
   ("r124_right", "r128_right"),
   ("r124_row", "r128_row"),
   ("r124_value", "r128_value"),
   ("r124_z", "r112_z"),
   ("r125_value", "r129_value"),
   ("r125_z", "r129_z"),
   ("r126_value", "r70_value"),
   ("r126_z", "r70_z"),
   ("r127_value", "r71_value"),
   ("r127_z", "r71_z"),
   ("r128_col", "r124_col"),
   ("r128_lane", "r124_lane"),
   ("r128_left", "r124_left"),
   ("r128_right", "r124_right"),
   ("r128_row", "r124_row"),
   ("r128_value", "r68_value"),
   ("r129_value", "r69_value"),
   ("r129_z", "r113_z"),
   ("r68_col", "r72_col"),
   ("r68_group", "r72_group"),
   ("r68_lane", "r72_lane"),
   ("r68_left", "r72_left"),
   ("r68_right", "r72_right"),
   ("r68_row", "r72_row"),
   ("r68_value", "r72_value"),
   ("r69_lane", "r73_lane"),
   ("r69_value", "r73_value"),
   ("r69_z", "r73_z"),
   ("r70_value", "r74_value"),
   ("r70_z", "r74_z"),
   ("r71_value", "r75_value"),
   ("r71_z", "r75_z"),
   ("r72_col", "r68_col"),
   ("r72_group", "r68_group"),
   ("r72_lane", "r68_lane"),
   ("r72_left", "r68_left"),
   ("r72_right", "r68_right"),
   ("r72_row", "r68_row"),
   ("r72_value", "r76_value"),
   ("r72_z", "r76_z"),
   ("r73_lane", "r69_lane"),
   ("r73_value", "r77_value"),
   ("r73_z", "r77_z"),
   ("r74_value", "r78_value"),
   ("r74_z", "r78_z"),
   ("r75_value", "r79_value"),
   ("r75_z", "r79_z"),
   ("r76_value", "r80_value"),
   ("r76_z", "r80_z"),
   ("r77_value", "r81_value"),
   ("r77_z", "r81_z"),
   ("r78_value", "r82_value"),
   ("r78_z", "r82_z"),
   ("r79_value", "r83_value"),
   ("r79_z", "r83_z"),
   ("r80_value", "r84_value"),
   ("r80_z", "r84_z"),
   ("r81_value", "r85_value"),
   ("r81_z", "r85_z"),
   ("r82_value", "r86_value"),
   ("r82_z", "r86_z"),
   ("r83_value", "r87_value"),
   ("r83_z", "r87_z"),
   ("r84_value", "r88_value"),
   ("r84_z", "r88_z"),
   ("r85_value", "r89_value"),
   ("r85_z", "r89_z"),
   ("r86_value", "r90_value"),
   ("r86_z", "r90_z"),
   ("r87_value", "r91_value"),
   ("r87_z", "r91_z"),
   ("r88_value", "r92_value"),
   ("r88_z", "r92_z"),
   ("r89_value", "r93_value"),
   ("r89_z", "r93_z"),
   ("r90_value", "r94_value"),
   ("r90_z", "r94_z"),
   ("r91_value", "r95_value"),
   ("r91_z", "r95_z"),
   ("r92_col", "r96_col"),
   ("r92_lane", "r96_lane"),
   ("r92_left", "r96_left"),
   ("r92_right", "r96_right"),
   ("r92_row", "r96_row"),
   ("r92_value", "r96_value"),
   ("r92_z", "r72_z"),
   ("r93_value", "r97_value"),
   ("r93_z", "r97_z"),
   ("r94_value", "r98_value"),
   ("r94_z", "r98_z"),
   ("r95_value", "r99_value"),
   ("r95_z", "r99_z"),
   ("r96_col", "r92_col"),
   ("r96_lane", "r92_lane"),
   ("r96_left", "r92_left"),
   ("r96_right", "r92_right"),
   ("r96_row", "r92_row"),
   ("r96_value", "r100_value"),
   ("r96_z", "r100_z"),
   ("r97_lane", "r101_lane"),
   ("r97_value", "r101_value"),
   ("r97_z", "r101_z"),
   ("r98_value", "r102_value"),
   ("r98_z", "r102_z"),
   ("r99_value", "r103_value"),
   ("r99_z", "r103_z")]

private def regionStrings : List (String × String) :=
  [("vcat_4", "vcat_5"),
   ("vcat_5", "vcat_6"),
   ("vcat_6", "vcat_7"),
   ("vcat_7", "vcat_4"),
   ("vmul_20", "vmul_21"),
   ("vmul_21", "vmul_22"),
   ("vmul_22", "vmul_23"),
   ("vmul_23", "vmul_24"),
   ("vmul_24", "vmul_25"),
   ("vmul_25", "vmul_26"),
   ("vmul_26", "vmul_27"),
   ("vmul_27", "vmul_28"),
   ("vmul_28", "vmul_29"),
   ("vmul_29", "vmul_30"),
   ("vmul_30", "vmul_31"),
   ("vmul_31", "vmul_32"),
   ("vmul_32", "vmul_33"),
   ("vmul_33", "vmul_34"),
   ("vmul_34", "vmul_35"),
   ("vmul_35", "vmul_36"),
   ("vmul_36", "vmul_37"),
   ("vmul_37", "vmul_38"),
   ("vmul_38", "vmul_39"),
   ("vmul_39", "vmul_40"),
   ("vmul_40", "vmul_41"),
   ("vmul_41", "vmul_42"),
   ("vmul_42", "vmul_43"),
   ("vmul_43", "vmul_20"),
   ("vslice_backward", "vslice_backward_1"),
   ("vslice_backward_1", "vslice_backward_2"),
   ("vslice_backward_2", "vslice_backward_3"),
   ("vslice_backward_3", "vslice_backward_4"),
   ("vslice_backward_4", "vslice_backward"),
   ("vto_copy_16", "vto_copy_18"),
   ("vto_copy_18", "vto_copy_20"),
   ("vto_copy_20", "vto_copy_16"),
   ("vto_copy_24", "vto_copy_26"),
   ("vto_copy_25", "vto_copy_27"),
   ("vto_copy_26", "vto_copy_28"),
   ("vto_copy_27", "vto_copy_29"),
   ("vto_copy_28", "vto_copy_24"),
   ("vto_copy_29", "vto_copy_25")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_dx.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["out", "vadd_10", "vadd_11", "vadd_12",
   "vadd_13", "vadd_14", "vadd_15", "vadd_7",
   "vadd_8", "vadd_9", "vbmm_2", "vbmm_4",
   "vbmm_5", "vcat_3", "vcat_4", "vcat_5",
   "vcat_6", "vdiv", "vdiv_1", "vmm_6",
   "vmm_7", "vmm_8", "vmm_9", "vmul_20",
   "vmul_21", "vmul_22", "vmul_23", "vmul_24",
   "vmul_25", "vmul_26", "vmul_27", "vmul_28",
   "vmul_29", "vmul_30", "vmul_31", "vmul_32",
   "vmul_33", "vmul_34", "vmul_35", "vmul_36",
   "vmul_37", "vmul_38", "vmul_39", "vmul_40",
   "vmul_41", "vmul_42", "vneg", "vneg_1",
   "vpow_3", "vpow_4", "vpow_5", "vpow_6",
   "vrsqrt", "vrsqrt_1", "vslice_backward", "vslice_backward_1",
   "vslice_backward_2", "vslice_backward_3", "vsum_1", "vsum_2",
   "vsum_3", "vto_copy", "vto_copy_1", "vto_copy_16",
   "vto_copy_18", "vto_copy_2", "vto_copy_24", "vto_copy_25",
   "vto_copy_26", "vto_copy_27", "vto_copy_3", "vto_copy_4",
   "vto_copy_5"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource
