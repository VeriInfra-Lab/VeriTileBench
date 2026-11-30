import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_dx.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r100_value" : RegName), ("r103_value" : RegName), ("r106_value" : RegName), ("r109_value" : RegName), ("r112_value" : RegName), ("r115_value" : RegName), ("r118_value" : RegName), ("r121_value" : RegName), ("r124_value" : RegName), ("r127_value" : RegName), ("r130_value" : RegName), ("r133_value" : RegName), ("r136_value" : RegName), ("r139_value" : RegName), ("r142_value" : RegName), ("r145_value" : RegName), ("r148_value" : RegName), ("r40_value" : RegName), ("r43_value" : RegName), ("r46_value" : RegName), ("r49_value" : RegName), ("r52_value" : RegName), ("r55_value" : RegName), ("r58_value" : RegName), ("r61_value" : RegName), ("r64_value" : RegName), ("r67_value" : RegName), ("r70_value" : RegName), ("r73_value" : RegName), ("r76_value" : RegName), ("r79_value" : RegName), ("r82_value" : RegName), ("r85_value" : RegName), ("r88_value" : RegName), ("r91_value" : RegName), ("r94_value" : RegName), ("r97_value" : RegName)],
   [("r100_z" : RegName), ("r103_z" : RegName), ("r106_z" : RegName), ("r109_z" : RegName), ("r112_z" : RegName), ("r91_z" : RegName), ("r94_z" : RegName), ("r97_z" : RegName)],
   [("r101_value" : RegName), ("r104_value" : RegName), ("r107_value" : RegName), ("r110_value" : RegName), ("r113_value" : RegName), ("r116_value" : RegName), ("r119_value" : RegName), ("r122_value" : RegName), ("r125_value" : RegName), ("r128_value" : RegName), ("r131_value" : RegName), ("r134_value" : RegName), ("r137_value" : RegName), ("r140_value" : RegName), ("r143_value" : RegName), ("r146_value" : RegName), ("r38_value" : RegName), ("r41_value" : RegName), ("r44_value" : RegName), ("r47_value" : RegName), ("r50_value" : RegName), ("r53_value" : RegName), ("r56_value" : RegName), ("r59_value" : RegName), ("r62_value" : RegName), ("r65_value" : RegName), ("r68_value" : RegName), ("r71_value" : RegName), ("r74_value" : RegName), ("r77_value" : RegName), ("r80_value" : RegName), ("r83_value" : RegName), ("r86_value" : RegName), ("r89_value" : RegName), ("r92_value" : RegName), ("r95_value" : RegName), ("r98_value" : RegName)],
   [("r101_z" : RegName), ("r104_z" : RegName), ("r107_z" : RegName), ("r110_z" : RegName), ("r113_z" : RegName), ("r116_z" : RegName), ("r119_z" : RegName), ("r122_z" : RegName), ("r125_z" : RegName), ("r128_z" : RegName), ("r83_z" : RegName), ("r86_z" : RegName), ("r89_z" : RegName), ("r92_z" : RegName), ("r95_z" : RegName), ("r98_z" : RegName)],
   [("r102_value" : RegName), ("r105_value" : RegName), ("r108_value" : RegName), ("r111_value" : RegName), ("r114_value" : RegName), ("r117_value" : RegName), ("r120_value" : RegName), ("r123_value" : RegName), ("r126_value" : RegName), ("r129_value" : RegName), ("r132_value" : RegName), ("r135_value" : RegName), ("r138_value" : RegName), ("r141_value" : RegName), ("r144_value" : RegName), ("r147_value" : RegName), ("r39_value" : RegName), ("r42_value" : RegName), ("r45_value" : RegName), ("r48_value" : RegName), ("r51_value" : RegName), ("r54_value" : RegName), ("r57_value" : RegName), ("r60_value" : RegName), ("r63_value" : RegName), ("r66_value" : RegName), ("r69_value" : RegName), ("r72_value" : RegName), ("r75_value" : RegName), ("r78_value" : RegName), ("r81_value" : RegName), ("r84_value" : RegName), ("r87_value" : RegName), ("r90_value" : RegName), ("r93_value" : RegName), ("r96_value" : RegName), ("r99_value" : RegName)],
   [("r102_z" : RegName), ("r105_z" : RegName), ("r108_z" : RegName), ("r111_z" : RegName), ("r114_z" : RegName), ("r117_z" : RegName), ("r120_z" : RegName), ("r123_z" : RegName), ("r126_z" : RegName), ("r129_z" : RegName), ("r90_z" : RegName), ("r93_z" : RegName), ("r96_z" : RegName), ("r99_z" : RegName)],
   [("r112_col" : RegName), ("r115_col" : RegName)],
   [("r112_lane" : RegName), ("r115_lane" : RegName)],
   [("r112_left" : RegName), ("r115_left" : RegName)],
   [("r112_right" : RegName), ("r115_right" : RegName)],
   [("r112_row" : RegName), ("r115_row" : RegName)],
   [("r115_z" : RegName), ("r118_z" : RegName), ("r121_z" : RegName), ("r124_z" : RegName), ("r127_z" : RegName), ("r130_z" : RegName), ("r133_z" : RegName), ("r136_z" : RegName), ("r139_z" : RegName), ("r142_z" : RegName), ("r145_z" : RegName), ("r148_z" : RegName)],
   [("r117_lane" : RegName), ("r120_lane" : RegName)],
   [("r128_col" : RegName), ("r131_col" : RegName)],
   [("r128_lane" : RegName), ("r131_lane" : RegName)],
   [("r128_left" : RegName), ("r131_left" : RegName)],
   [("r128_right" : RegName), ("r131_right" : RegName)],
   [("r128_row" : RegName), ("r131_row" : RegName)],
   [("r129_col" : RegName), ("r132_col" : RegName)],
   [("r129_lane" : RegName), ("r132_lane" : RegName)],
   [("r129_left" : RegName), ("r132_left" : RegName)],
   [("r129_right" : RegName), ("r132_right" : RegName)],
   [("r129_row" : RegName), ("r132_row" : RegName)],
   [("r131_z" : RegName), ("r134_z" : RegName), ("r137_z" : RegName), ("r140_z" : RegName), ("r143_z" : RegName), ("r146_z" : RegName)],
   [("r132_z" : RegName), ("r135_z" : RegName), ("r138_z" : RegName), ("r141_z" : RegName), ("r144_z" : RegName)],
   [("r134_lane" : RegName), ("r137_lane" : RegName)],
   [("r144_col" : RegName), ("r147_col" : RegName)],
   [("r144_lane" : RegName), ("r147_lane" : RegName)],
   [("r144_left" : RegName), ("r147_left" : RegName)],
   [("r144_right" : RegName), ("r147_right" : RegName)],
   [("r144_row" : RegName), ("r147_row" : RegName)],
   [("r38_col" : RegName), ("r41_col" : RegName)],
   [("r38_lane" : RegName), ("r41_lane" : RegName), ("r44_lane" : RegName)],
   [("r38_left" : RegName), ("r41_left" : RegName)],
   [("r38_right" : RegName), ("r41_right" : RegName)],
   [("r38_row" : RegName), ("r41_row" : RegName)],
   [("r39_z" : RegName), ("r42_z" : RegName), ("r45_z" : RegName), ("r48_z" : RegName)],
   [("r40_z" : RegName), ("r43_z" : RegName), ("r46_z" : RegName), ("r49_z" : RegName), ("r52_z" : RegName), ("r55_z" : RegName), ("r58_z" : RegName), ("r61_z" : RegName), ("r64_z" : RegName), ("r67_z" : RegName), ("r70_z" : RegName), ("r73_z" : RegName), ("r76_z" : RegName), ("r79_z" : RegName), ("r82_z" : RegName)],
   [("r41_z" : RegName), ("r44_z" : RegName), ("r47_z" : RegName)],
   [("r47_col" : RegName), ("r50_col" : RegName)],
   [("r47_lane" : RegName), ("r50_lane" : RegName)],
   [("r47_left" : RegName), ("r50_left" : RegName)],
   [("r47_right" : RegName), ("r50_right" : RegName)],
   [("r47_row" : RegName), ("r50_row" : RegName)],
   [("r48_col" : RegName), ("r51_col" : RegName)],
   [("r48_lane" : RegName), ("r51_lane" : RegName), ("r54_lane" : RegName)],
   [("r48_left" : RegName), ("r51_left" : RegName)],
   [("r48_right" : RegName), ("r51_right" : RegName)],
   [("r48_row" : RegName), ("r51_row" : RegName)],
   [("r50_z" : RegName), ("r53_z" : RegName), ("r56_z" : RegName), ("r59_z" : RegName), ("r62_z" : RegName), ("r65_z" : RegName), ("r68_z" : RegName), ("r71_z" : RegName), ("r74_z" : RegName)],
   [("r51_z" : RegName), ("r54_z" : RegName), ("r57_z" : RegName)],
   [("r57_col" : RegName), ("r60_col" : RegName)],
   [("r57_lane" : RegName), ("r60_lane" : RegName)],
   [("r57_left" : RegName), ("r60_left" : RegName)],
   [("r57_right" : RegName), ("r60_right" : RegName)],
   [("r57_row" : RegName), ("r60_row" : RegName)],
   [("r60_z" : RegName), ("r63_z" : RegName), ("r66_z" : RegName), ("r69_z" : RegName), ("r72_z" : RegName), ("r75_z" : RegName), ("r78_z" : RegName), ("r81_z" : RegName)],
   [("r74_col" : RegName), ("r77_col" : RegName)],
   [("r74_group" : RegName), ("r77_group" : RegName)],
   [("r74_lane" : RegName), ("r77_lane" : RegName)],
   [("r74_left" : RegName), ("r77_left" : RegName)],
   [("r74_right" : RegName), ("r77_right" : RegName)],
   [("r74_row" : RegName), ("r77_row" : RegName)],
   [("r77_z" : RegName), ("r80_z" : RegName)],
   [("r78_lane" : RegName), ("r81_lane" : RegName), ("r84_lane" : RegName), ("r87_lane" : RegName), ("r90_lane" : RegName)],
   [("r78_maximum" : RegName), ("r81_maximum" : RegName)],
   [("r78_row_values" : RegName), ("r81_row_values" : RegName)],
   [("r78_total" : RegName), ("r81_total" : RegName)],
   [("r78_weights" : RegName), ("r81_weights" : RegName)],
   [("r80_col" : RegName), ("r83_col" : RegName)],
   [("r80_lane" : RegName), ("r83_lane" : RegName)],
   [("r80_left" : RegName), ("r83_left" : RegName)],
   [("r80_right" : RegName), ("r83_right" : RegName)],
   [("r80_row" : RegName), ("r83_row" : RegName)],
   [("r81_col" : RegName), ("r84_col" : RegName)],
   [("r81_group" : RegName), ("r84_group" : RegName)],
   [("r81_left" : RegName), ("r84_left" : RegName)],
   [("r81_right" : RegName), ("r84_right" : RegName)],
   [("r81_row" : RegName), ("r84_row" : RegName)],
   [("r82_col" : RegName), ("r85_col" : RegName)],
   [("r82_group" : RegName), ("r85_group" : RegName)],
   [("r82_lane" : RegName), ("r85_lane" : RegName)],
   [("r82_left" : RegName), ("r85_left" : RegName)],
   [("r82_right" : RegName), ("r85_right" : RegName)],
   [("r82_row" : RegName), ("r85_row" : RegName)],
   [("r84_dot_grad" : RegName), ("r87_dot_grad" : RegName)],
   [("r84_row_grad" : RegName), ("r87_row_grad" : RegName)],
   [("r84_row_values" : RegName), ("r87_row_values" : RegName)],
   [("r84_weighted" : RegName), ("r87_weighted" : RegName)],
   [("r84_z" : RegName), ("r87_z" : RegName)],
   [("r85_z" : RegName), ("r88_z" : RegName)],
   [("r87_col" : RegName), ("r90_col" : RegName)],
   [("r87_group" : RegName), ("r90_group" : RegName)],
   [("r87_left" : RegName), ("r90_left" : RegName)],
   [("r87_right" : RegName), ("r90_right" : RegName)],
   [("r87_row" : RegName), ("r90_row" : RegName)],
   [("r88_col" : RegName), ("r91_col" : RegName)],
   [("r88_group" : RegName), ("r91_group" : RegName)],
   [("r88_lane" : RegName), ("r91_lane" : RegName)],
   [("r88_left" : RegName), ("r91_left" : RegName)],
   [("r88_right" : RegName), ("r91_right" : RegName)],
   [("r88_row" : RegName), ("r91_row" : RegName)],
   [("r89_lane" : RegName), ("r92_lane" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("vadd_10" : RegionName), ("vadd_11" : RegionName), ("vadd_12" : RegionName), ("vadd_13" : RegionName), ("vadd_14" : RegionName), ("vadd_15" : RegionName), ("vadd_16" : RegionName), ("vadd_2" : RegionName), ("vadd_3" : RegionName), ("vadd_4" : RegionName), ("vadd_5" : RegionName), ("vadd_6" : RegionName), ("vadd_7" : RegionName), ("vadd_8" : RegionName), ("vadd_9" : RegionName)],
   [("vbmm" : RegionName), ("vbmm_2" : RegionName), ("vbmm_4" : RegionName), ("vbmm_6" : RegionName)],
   [("vbmm_3" : RegionName), ("vbmm_5" : RegionName), ("vbmm_7" : RegionName)],
   [("vcat_10" : RegionName), ("vcat_11" : RegionName), ("vcat_4" : RegionName), ("vcat_5" : RegionName), ("vcat_6" : RegionName), ("vcat_7" : RegionName), ("vcat_8" : RegionName), ("vcat_9" : RegionName)],
   [("vdiv_1" : RegionName), ("vdiv_2" : RegionName), ("vdiv_3" : RegionName)],
   [("vmul_10" : RegionName), ("vmul_14" : RegionName), ("vmul_18" : RegionName), ("vmul_22" : RegionName), ("vmul_26" : RegionName), ("vmul_30" : RegionName), ("vmul_34" : RegionName), ("vmul_38" : RegionName), ("vmul_42" : RegionName), ("vmul_46" : RegionName)],
   [("vmul_11" : RegionName), ("vmul_15" : RegionName), ("vmul_19" : RegionName), ("vmul_23" : RegionName), ("vmul_27" : RegionName), ("vmul_31" : RegionName), ("vmul_35" : RegionName), ("vmul_39" : RegionName), ("vmul_43" : RegionName), ("vmul_47" : RegionName)],
   [("vmul_12" : RegionName), ("vmul_16" : RegionName), ("vmul_20" : RegionName), ("vmul_24" : RegionName), ("vmul_28" : RegionName), ("vmul_32" : RegionName), ("vmul_36" : RegionName), ("vmul_40" : RegionName), ("vmul_44" : RegionName), ("vmul_48" : RegionName)],
   [("vmul_13" : RegionName), ("vmul_17" : RegionName), ("vmul_21" : RegionName), ("vmul_25" : RegionName), ("vmul_29" : RegionName), ("vmul_33" : RegionName), ("vmul_37" : RegionName), ("vmul_41" : RegionName), ("vmul_45" : RegionName), ("vmul_9" : RegionName)],
   [("vpow_2" : RegionName), ("vpow_3" : RegionName), ("vpow_4" : RegionName), ("vpow_5" : RegionName), ("vpow_6" : RegionName), ("vpow_7" : RegionName), ("vpow_8" : RegionName)],
   [("vto_copy_14" : RegionName), ("vto_copy_17" : RegionName)],
   [("vto_copy_15" : RegionName), ("vto_copy_18" : RegionName), ("vto_copy_20" : RegionName), ("vto_copy_22" : RegionName), ("vto_copy_24" : RegionName), ("vto_copy_26" : RegionName), ("vto_copy_28" : RegionName), ("vto_copy_30" : RegionName)],
   [("vto_copy_19" : RegionName), ("vto_copy_21" : RegionName), ("vto_copy_23" : RegionName), ("vto_copy_25" : RegionName), ("vto_copy_27" : RegionName), ("vto_copy_29" : RegionName), ("vto_copy_31" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["input0", "input1", "out", "vadd_10", "vadd_11", "vadd_12", "vadd_13", "vadd_14", "vadd_15", "vadd_2", "vadd_3", "vadd_4"]

private def ports1 : List RegionName :=
  ["vadd_5", "vadd_6", "vadd_7", "vadd_8", "vadd_9", "vbmm", "vbmm_2", "vbmm_3", "vbmm_4", "vbmm_5", "vcat_10", "vcat_4"]

private def ports2 : List RegionName :=
  ["vcat_5", "vcat_6", "vcat_7", "vcat_8", "vcat_9", "vdiv_1", "vdiv_2", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2"]

private def ports3 : List RegionName :=
  ["vmm_3", "vmm_5", "vmm_6", "vmm_7", "vmm_8", "vmm_9", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15"]

private def ports4 : List RegionName :=
  ["vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_20", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vmul_25", "vmul_26", "vmul_27"]

private def ports5 : List RegionName :=
  ["vmul_28", "vmul_29", "vmul_30", "vmul_31", "vmul_32", "vmul_33", "vmul_34", "vmul_35", "vmul_36", "vmul_37", "vmul_38", "vmul_39"]

private def ports6 : List RegionName :=
  ["vmul_40", "vmul_41", "vmul_42", "vmul_43", "vmul_44", "vmul_9", "vneg", "vneg_1", "vpow_2", "vpow_3", "vpow_4", "vpow_5"]

private def ports7 : List RegionName :=
  ["vpow_6", "vpow_7", "vrsqrt", "vrsqrt_1", "vslice_backward", "vslice_backward_1", "vslice_backward_2", "vslice_backward_3", "vsoftmax", "vsoftmax_backward_data", "vsub_4", "vsub_5"]

private def ports8 : List RegionName :=
  ["vsum_1", "vsum_2", "vsum_3", "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_15", "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21"]

private def ports9 : List RegionName :=
  ["vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_26", "vto_copy_27", "vto_copy_28", "vto_copy_29", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6"]

private def ports10 : List RegionName :=
  ["vwhere"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5 ++ ports6 ++ ports7 ++ ports8 ++ ports9 ++ ports10

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

private theorem cap5 : ports5.all sameCapacity = Bool.true := by decide +kernel

private theorem cap6 : ports6.all sameCapacity = Bool.true := by decide +kernel

private theorem cap7 : ports7.all sameCapacity = Bool.true := by decide +kernel

private theorem cap8 : ports8.all sameCapacity = Bool.true := by decide +kernel

private theorem cap9 : ports9.all sameCapacity = Bool.true := by decide +kernel

private theorem cap10 : ports10.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, cap5, cap6, cap7, cap8, cap9, cap10, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceTailSource
