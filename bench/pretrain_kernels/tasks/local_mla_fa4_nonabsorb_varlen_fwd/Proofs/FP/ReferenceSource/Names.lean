import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r29_value", "r83_value"),
   ("r29_z", "r38_z"),
   ("r30_value", "r84_value"),
   ("r30_z", "r48_z"),
   ("r31_value", "r82_value"),
   ("r31_z", "r82_z"),
   ("r32_value", "r29_value"),
   ("r32_z", "r29_z"),
   ("r33_lane", "r36_lane"),
   ("r33_value", "r30_value"),
   ("r33_z", "r30_z"),
   ("r34_value", "r31_value"),
   ("r34_z", "r31_z"),
   ("r35_value", "r32_value"),
   ("r35_z", "r32_z"),
   ("r36_lane", "r33_lane"),
   ("r36_value", "r33_value"),
   ("r36_z", "r33_z"),
   ("r37_value", "r34_value"),
   ("r37_z", "r34_z"),
   ("r38_col", "r41_col"),
   ("r38_lane", "r44_lane"),
   ("r38_left", "r41_left"),
   ("r38_right", "r41_right"),
   ("r38_row", "r41_row"),
   ("r38_value", "r35_value"),
   ("r38_z", "r35_z"),
   ("r39_value", "r36_value"),
   ("r39_z", "r36_z"),
   ("r40_value", "r37_value"),
   ("r40_z", "r37_z"),
   ("r41_col", "r38_col"),
   ("r41_lane", "r38_lane"),
   ("r41_left", "r38_left"),
   ("r41_right", "r38_right"),
   ("r41_row", "r38_row"),
   ("r41_value", "r38_value"),
   ("r41_z", "r47_z"),
   ("r42_value", "r39_value"),
   ("r42_z", "r39_z"),
   ("r43_value", "r40_value"),
   ("r43_z", "r40_z"),
   ("r44_lane", "r41_lane"),
   ("r44_value", "r41_value"),
   ("r44_z", "r41_z"),
   ("r45_value", "r42_value"),
   ("r45_z", "r42_z"),
   ("r46_value", "r43_value"),
   ("r46_z", "r43_z"),
   ("r47_col", "r50_col"),
   ("r47_lane", "r50_lane"),
   ("r47_left", "r50_left"),
   ("r47_right", "r50_right"),
   ("r47_row", "r50_row"),
   ("r47_value", "r44_value"),
   ("r47_z", "r44_z"),
   ("r48_col", "r51_col"),
   ("r48_lane", "r54_lane"),
   ("r48_left", "r51_left"),
   ("r48_right", "r51_right"),
   ("r48_row", "r51_row"),
   ("r48_value", "r45_value"),
   ("r48_z", "r45_z"),
   ("r49_value", "r46_value"),
   ("r49_z", "r46_z"),
   ("r50_col", "r47_col"),
   ("r50_lane", "r47_lane"),
   ("r50_left", "r47_left"),
   ("r50_right", "r47_right"),
   ("r50_row", "r47_row"),
   ("r50_value", "r47_value"),
   ("r50_z", "r74_z"),
   ("r51_col", "r48_col"),
   ("r51_lane", "r48_lane"),
   ("r51_left", "r48_left"),
   ("r51_right", "r48_right"),
   ("r51_row", "r48_row"),
   ("r51_value", "r48_value"),
   ("r51_z", "r57_z"),
   ("r52_value", "r49_value"),
   ("r52_z", "r49_z"),
   ("r53_value", "r50_value"),
   ("r53_z", "r50_z"),
   ("r54_lane", "r51_lane"),
   ("r54_value", "r51_value"),
   ("r54_z", "r51_z"),
   ("r55_value", "r52_value"),
   ("r55_z", "r52_z"),
   ("r56_value", "r53_value"),
   ("r56_z", "r53_z"),
   ("r57_col", "r60_col"),
   ("r57_lane", "r60_lane"),
   ("r57_left", "r60_left"),
   ("r57_right", "r60_right"),
   ("r57_row", "r60_row"),
   ("r57_value", "r54_value"),
   ("r57_z", "r54_z"),
   ("r58_value", "r55_value"),
   ("r58_z", "r55_z"),
   ("r59_value", "r56_value"),
   ("r59_z", "r56_z"),
   ("r60_col", "r57_col"),
   ("r60_lane", "r57_lane"),
   ("r60_left", "r57_left"),
   ("r60_right", "r57_right"),
   ("r60_row", "r57_row"),
   ("r60_value", "r57_value"),
   ("r60_z", "r81_z"),
   ("r61_value", "r58_value"),
   ("r61_z", "r58_z"),
   ("r62_value", "r59_value"),
   ("r62_z", "r59_z"),
   ("r63_value", "r60_value"),
   ("r63_z", "r60_z"),
   ("r64_value", "r61_value"),
   ("r64_z", "r61_z"),
   ("r65_value", "r62_value"),
   ("r65_z", "r62_z"),
   ("r66_value", "r63_value"),
   ("r66_z", "r63_z"),
   ("r67_value", "r64_value"),
   ("r67_z", "r64_z"),
   ("r68_value", "r65_value"),
   ("r68_z", "r65_z"),
   ("r69_value", "r66_value"),
   ("r69_z", "r66_z"),
   ("r70_value", "r67_value"),
   ("r70_z", "r67_z"),
   ("r71_value", "r68_value"),
   ("r71_z", "r68_z"),
   ("r72_value", "r69_value"),
   ("r72_z", "r69_z"),
   ("r73_value", "r70_value"),
   ("r73_z", "r70_z"),
   ("r74_col", "r77_col"),
   ("r74_group", "r77_group"),
   ("r74_lane", "r77_lane"),
   ("r74_left", "r77_left"),
   ("r74_right", "r77_right"),
   ("r74_row", "r77_row"),
   ("r74_value", "r71_value"),
   ("r74_z", "r71_z"),
   ("r75_value", "r72_value"),
   ("r75_z", "r72_z"),
   ("r76_value", "r73_value"),
   ("r76_z", "r73_z"),
   ("r77_col", "r74_col"),
   ("r77_group", "r74_group"),
   ("r77_lane", "r74_lane"),
   ("r77_left", "r74_left"),
   ("r77_right", "r74_right"),
   ("r77_row", "r74_row"),
   ("r77_value", "r74_value"),
   ("r77_z", "r80_z"),
   ("r78_lane", "r84_lane"),
   ("r78_maximum", "r81_maximum"),
   ("r78_row_values", "r81_row_values"),
   ("r78_total", "r81_total"),
   ("r78_value", "r75_value"),
   ("r78_weights", "r81_weights"),
   ("r78_z", "r75_z"),
   ("r79_value", "r76_value"),
   ("r79_z", "r76_z"),
   ("r80_col", "r83_col"),
   ("r80_group", "r83_group"),
   ("r80_lane", "r83_lane"),
   ("r80_left", "r83_left"),
   ("r80_right", "r83_right"),
   ("r80_row", "r83_row"),
   ("r80_value", "r77_value"),
   ("r80_z", "r77_z"),
   ("r81_col", "r84_col"),
   ("r81_lane", "r78_lane"),
   ("r81_left", "r84_left"),
   ("r81_maximum", "r78_maximum"),
   ("r81_right", "r84_right"),
   ("r81_row", "r84_row"),
   ("r81_row_values", "r78_row_values"),
   ("r81_total", "r78_total"),
   ("r81_value", "r78_value"),
   ("r81_weights", "r78_weights"),
   ("r81_z", "r78_z"),
   ("r82_value", "r79_value"),
   ("r82_z", "r79_z"),
   ("r83_col", "r80_col"),
   ("r83_group", "r80_group"),
   ("r83_lane", "r80_lane"),
   ("r83_left", "r80_left"),
   ("r83_right", "r80_right"),
   ("r83_row", "r80_row"),
   ("r83_value", "r80_value"),
   ("r84_col", "r81_col"),
   ("r84_lane", "r81_lane"),
   ("r84_left", "r81_left"),
   ("r84_right", "r81_right"),
   ("r84_row", "r81_row"),
   ("r84_value", "r81_value")]

private def regionStrings : List (String × String) :=
  [("vadd_2", "vcat"),
   ("vadd_3", "vadd_2"),
   ("vadd_4", "vadd_3"),
   ("vadd_5", "vadd_4"),
   ("vadd_6", "vadd_5"),
   ("vadd_7", "vadd_6"),
   ("vbmm", "vbmm_2"),
   ("vbmm_1", "vbmm_3"),
   ("vbmm_2", "vbmm"),
   ("vbmm_3", "vbmm_1"),
   ("vcat", "vadd_7"),
   ("vcat_2", "vcat_3"),
   ("vcat_3", "vcat_2"),
   ("vcat_4", "vcat_8"),
   ("vcat_5", "vcat_4"),
   ("vcat_6", "vcat_5"),
   ("vcat_7", "vcat_6"),
   ("vcat_8", "vcat_7"),
   ("vmul_10", "vmul_22"),
   ("vmul_11", "vmul_23"),
   ("vmul_12", "vmul_24"),
   ("vmul_13", "vmul_9"),
   ("vmul_14", "vmul_10"),
   ("vmul_15", "vmul_11"),
   ("vmul_16", "vmul_12"),
   ("vmul_17", "vmul_13"),
   ("vmul_18", "vmul_14"),
   ("vmul_19", "vmul_15"),
   ("vmul_20", "vmul_16"),
   ("vmul_21", "vmul_17"),
   ("vmul_22", "vmul_18"),
   ("vmul_23", "vmul_19"),
   ("vmul_24", "vmul_20"),
   ("vmul_25", "vmul_21"),
   ("vmul_9", "vmul_25"),
   ("vpow_2", "vpow_4"),
   ("vpow_3", "vpow_2"),
   ("vpow_4", "vpow_3"),
   ("vto_copy_14", "vto_copy_17"),
   ("vto_copy_15", "vto_copy_24"),
   ("vto_copy_17", "vto_copy_14"),
   ("vto_copy_18", "vto_copy_15"),
   ("vto_copy_19", "vto_copy_25"),
   ("vto_copy_20", "vto_copy_18"),
   ("vto_copy_21", "vto_copy_19"),
   ("vto_copy_22", "vto_copy_20"),
   ("vto_copy_23", "vto_copy_21"),
   ("vto_copy_24", "vto_copy_22"),
   ("vto_copy_25", "vto_copy_23")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "out", "parameter0", "parameter1",
   "parameter2", "parameter3", "parameter4", "parameter5",
   "parameter6", "vadd", "vadd_1", "vadd_2",
   "vadd_3", "vadd_4", "vadd_5", "vadd_6",
   "vadd_7", "vbitwise_and", "vbmm_2", "vbmm_3",
   "vcat_3", "vcat_5", "vcat_6", "vcat_7",
   "vcat_8", "vcumsum_1", "veq", "vmean",
   "vmean_1", "vmm", "vmm_1", "vmm_2",
   "vmm_3", "vmm_4", "vmul", "vmul_1",
   "vmul_13", "vmul_14", "vmul_15", "vmul_16",
   "vmul_17", "vmul_18", "vmul_19", "vmul_2",
   "vmul_20", "vmul_21", "vmul_22", "vmul_23",
   "vmul_24", "vmul_25", "vmul_3", "vmul_4",
   "vmul_5", "vmul_6", "vne", "vpow_3",
   "vpow_4", "vrsqrt", "vrsqrt_1", "vsoftmax",
   "vsub", "vsub_1", "vsub_4", "vsub_5",
   "vto_copy", "vto_copy_1", "vto_copy_17", "vto_copy_18",
   "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22",
   "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_3",
   "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtril",
   "vwhere"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.ReferenceSource
