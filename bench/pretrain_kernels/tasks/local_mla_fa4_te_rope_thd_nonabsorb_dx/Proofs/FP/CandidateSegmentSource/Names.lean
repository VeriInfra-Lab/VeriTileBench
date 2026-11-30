import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateSegmentSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r100_dot_grad" : RegName), ("r98_dot_grad" : RegName)],
   [("r100_lane" : RegName), ("r98_lane" : RegName), ("r96_lane" : RegName), ("r94_lane" : RegName), ("r92_lane" : RegName)],
   [("r100_row_grad" : RegName), ("r98_row_grad" : RegName)],
   [("r100_row_values" : RegName), ("r98_row_values" : RegName)],
   [("r100_value" : RegName), ("r98_value" : RegName), ("r96_value" : RegName), ("r94_value" : RegName), ("r92_value" : RegName), ("r90_value" : RegName), ("r88_value" : RegName), ("r86_value" : RegName), ("r84_value" : RegName), ("r82_value" : RegName), ("r80_value" : RegName), ("r78_value" : RegName), ("r76_value" : RegName), ("r74_value" : RegName), ("r72_value" : RegName), ("r70_value" : RegName), ("r68_value" : RegName), ("r66_value" : RegName), ("r64_value" : RegName), ("r146_value" : RegName), ("r144_value" : RegName), ("r142_value" : RegName), ("r140_value" : RegName), ("r138_value" : RegName), ("r136_value" : RegName), ("r134_value" : RegName), ("r132_value" : RegName), ("r130_value" : RegName), ("r128_value" : RegName), ("r126_value" : RegName), ("r124_value" : RegName), ("r122_value" : RegName), ("r120_value" : RegName), ("r118_value" : RegName), ("r116_value" : RegName), ("r114_value" : RegName), ("r112_value" : RegName), ("r110_value" : RegName), ("r108_value" : RegName), ("r106_value" : RegName), ("r104_value" : RegName), ("r102_value" : RegName)],
   [("r100_weighted" : RegName), ("r98_weighted" : RegName)],
   [("r100_z" : RegName), ("r98_z" : RegName), ("r102_z" : RegName)],
   [("r101_col" : RegName), ("r103_col" : RegName)],
   [("r101_group" : RegName), ("r103_group" : RegName)],
   [("r101_lane" : RegName), ("r103_lane" : RegName)],
   [("r101_left" : RegName), ("r103_left" : RegName)],
   [("r101_right" : RegName), ("r103_right" : RegName)],
   [("r101_row" : RegName), ("r103_row" : RegName)],
   [("r101_value" : RegName), ("r99_value" : RegName), ("r97_value" : RegName), ("r95_value" : RegName), ("r93_value" : RegName), ("r91_value" : RegName), ("r89_value" : RegName), ("r87_value" : RegName), ("r85_value" : RegName), ("r83_value" : RegName), ("r81_value" : RegName), ("r79_value" : RegName), ("r77_value" : RegName), ("r75_value" : RegName), ("r73_value" : RegName), ("r71_value" : RegName), ("r69_value" : RegName), ("r67_value" : RegName), ("r65_value" : RegName), ("r145_value" : RegName), ("r143_value" : RegName), ("r141_value" : RegName), ("r139_value" : RegName), ("r137_value" : RegName), ("r135_value" : RegName), ("r133_value" : RegName), ("r131_value" : RegName), ("r129_value" : RegName), ("r127_value" : RegName), ("r125_value" : RegName), ("r123_value" : RegName), ("r121_value" : RegName), ("r119_value" : RegName), ("r117_value" : RegName), ("r115_value" : RegName), ("r113_value" : RegName), ("r111_value" : RegName), ("r109_value" : RegName), ("r107_value" : RegName), ("r105_value" : RegName), ("r103_value" : RegName)],
   [("r101_z" : RegName), ("r99_z" : RegName), ("r97_z" : RegName)],
   [("r102_col" : RegName), ("r104_col" : RegName)],
   [("r102_group" : RegName), ("r104_group" : RegName)],
   [("r102_lane" : RegName), ("r104_lane" : RegName)],
   [("r102_left" : RegName), ("r104_left" : RegName)],
   [("r102_right" : RegName), ("r104_right" : RegName)],
   [("r102_row" : RegName), ("r104_row" : RegName)],
   [("r103_z" : RegName), ("r109_z" : RegName), ("r107_z" : RegName), ("r105_z" : RegName)],
   [("r104_z" : RegName), ("r108_z" : RegName), ("r106_z" : RegName)],
   [("r108_col" : RegName), ("r110_col" : RegName)],
   [("r108_group" : RegName), ("r110_group" : RegName)],
   [("r108_lane" : RegName), ("r110_lane" : RegName)],
   [("r108_left" : RegName), ("r110_left" : RegName)],
   [("r108_right" : RegName), ("r110_right" : RegName)],
   [("r108_row" : RegName), ("r110_row" : RegName)],
   [("r109_col" : RegName), ("r111_col" : RegName)],
   [("r109_group" : RegName), ("r111_group" : RegName)],
   [("r109_lane" : RegName), ("r113_lane" : RegName), ("r111_lane" : RegName)],
   [("r109_left" : RegName), ("r111_left" : RegName)],
   [("r109_right" : RegName), ("r111_right" : RegName)],
   [("r109_row" : RegName), ("r111_row" : RegName)],
   [("r110_z" : RegName), ("r114_z" : RegName), ("r112_z" : RegName)],
   [("r111_dot_grad" : RegName), ("r113_dot_grad" : RegName)],
   [("r111_row_grad" : RegName), ("r113_row_grad" : RegName)],
   [("r111_row_values" : RegName), ("r113_row_values" : RegName)],
   [("r111_weighted" : RegName), ("r113_weighted" : RegName)],
   [("r111_z" : RegName), ("r115_z" : RegName), ("r113_z" : RegName)],
   [("r114_col" : RegName), ("r116_col" : RegName)],
   [("r114_group" : RegName), ("r116_group" : RegName)],
   [("r114_lane" : RegName), ("r116_lane" : RegName)],
   [("r114_left" : RegName), ("r116_left" : RegName)],
   [("r114_right" : RegName), ("r116_right" : RegName)],
   [("r114_row" : RegName), ("r116_row" : RegName)],
   [("r115_col" : RegName), ("r117_col" : RegName)],
   [("r115_group" : RegName), ("r117_group" : RegName)],
   [("r115_lane" : RegName), ("r117_lane" : RegName)],
   [("r115_left" : RegName), ("r117_left" : RegName)],
   [("r115_right" : RegName), ("r117_right" : RegName)],
   [("r115_row" : RegName), ("r117_row" : RegName)],
   [("r116_z" : RegName), ("r124_z" : RegName), ("r122_z" : RegName), ("r120_z" : RegName), ("r118_z" : RegName)],
   [("r117_z" : RegName), ("r125_z" : RegName), ("r123_z" : RegName), ("r121_z" : RegName), ("r119_z" : RegName)],
   [("r124_col" : RegName), ("r126_col" : RegName)],
   [("r124_group" : RegName), ("r126_group" : RegName)],
   [("r124_lane" : RegName), ("r126_lane" : RegName)],
   [("r124_left" : RegName), ("r126_left" : RegName)],
   [("r124_right" : RegName), ("r126_right" : RegName)],
   [("r124_row" : RegName), ("r126_row" : RegName)],
   [("r125_col" : RegName), ("r127_col" : RegName)],
   [("r125_group" : RegName), ("r127_group" : RegName)],
   [("r125_lane" : RegName), ("r129_lane" : RegName), ("r127_lane" : RegName)],
   [("r125_left" : RegName), ("r127_left" : RegName)],
   [("r125_right" : RegName), ("r127_right" : RegName)],
   [("r125_row" : RegName), ("r127_row" : RegName)],
   [("r126_z" : RegName), ("r130_z" : RegName), ("r128_z" : RegName)],
   [("r127_dot_grad" : RegName), ("r129_dot_grad" : RegName)],
   [("r127_row_grad" : RegName), ("r129_row_grad" : RegName)],
   [("r127_row_values" : RegName), ("r129_row_values" : RegName)],
   [("r127_weighted" : RegName), ("r129_weighted" : RegName)],
   [("r127_z" : RegName), ("r131_z" : RegName), ("r129_z" : RegName)],
   [("r130_col" : RegName), ("r132_col" : RegName)],
   [("r130_group" : RegName), ("r132_group" : RegName)],
   [("r130_lane" : RegName), ("r132_lane" : RegName)],
   [("r130_left" : RegName), ("r132_left" : RegName)],
   [("r130_right" : RegName), ("r132_right" : RegName)],
   [("r130_row" : RegName), ("r132_row" : RegName)],
   [("r131_col" : RegName), ("r133_col" : RegName)],
   [("r131_group" : RegName), ("r133_group" : RegName)],
   [("r131_lane" : RegName), ("r133_lane" : RegName)],
   [("r131_left" : RegName), ("r133_left" : RegName)],
   [("r131_right" : RegName), ("r133_right" : RegName)],
   [("r131_row" : RegName), ("r133_row" : RegName)],
   [("r132_z" : RegName), ("r142_z" : RegName), ("r140_z" : RegName), ("r138_z" : RegName), ("r136_z" : RegName), ("r134_z" : RegName)],
   [("r133_z" : RegName), ("r141_z" : RegName), ("r139_z" : RegName), ("r137_z" : RegName), ("r135_z" : RegName)],
   [("r140_lane" : RegName), ("r144_lane" : RegName), ("r142_lane" : RegName)],
   [("r141_col" : RegName), ("r143_col" : RegName)],
   [("r141_group" : RegName), ("r143_group" : RegName)],
   [("r141_lane" : RegName), ("r143_lane" : RegName)],
   [("r141_left" : RegName), ("r143_left" : RegName)],
   [("r141_right" : RegName), ("r143_right" : RegName)],
   [("r141_row" : RegName), ("r143_row" : RegName)],
   [("r142_col" : RegName), ("r144_col" : RegName)],
   [("r142_group" : RegName), ("r144_group" : RegName)],
   [("r142_left" : RegName), ("r144_left" : RegName)],
   [("r142_right" : RegName), ("r144_right" : RegName)],
   [("r142_row" : RegName), ("r144_row" : RegName)],
   [("r143_z" : RegName), ("r145_z" : RegName)],
   [("r144_z" : RegName), ("r146_z" : RegName)],
   [("r64_z" : RegName), ("r66_z" : RegName)],
   [("r65_z" : RegName), ("r95_z" : RegName), ("r93_z" : RegName), ("r91_z" : RegName), ("r89_z" : RegName), ("r87_z" : RegName), ("r85_z" : RegName), ("r83_z" : RegName), ("r81_z" : RegName), ("r79_z" : RegName), ("r77_z" : RegName), ("r75_z" : RegName), ("r73_z" : RegName), ("r71_z" : RegName), ("r69_z" : RegName), ("r67_z" : RegName)],
   [("r66_col" : RegName), ("r68_col" : RegName)],
   [("r66_group" : RegName), ("r68_group" : RegName)],
   [("r66_lane" : RegName), ("r68_lane" : RegName)],
   [("r66_left" : RegName), ("r68_left" : RegName)],
   [("r66_right" : RegName), ("r68_right" : RegName)],
   [("r66_row" : RegName), ("r68_row" : RegName)],
   [("r68_z" : RegName), ("r76_z" : RegName), ("r74_z" : RegName), ("r72_z" : RegName), ("r70_z" : RegName)],
   [("r72_lane" : RegName), ("r74_lane" : RegName)],
   [("r72_maximum" : RegName), ("r74_maximum" : RegName)],
   [("r72_row_values" : RegName), ("r74_row_values" : RegName)],
   [("r72_total" : RegName), ("r74_total" : RegName)],
   [("r72_weights" : RegName), ("r74_weights" : RegName)],
   [("r76_col" : RegName), ("r78_col" : RegName)],
   [("r76_group" : RegName), ("r78_group" : RegName)],
   [("r76_lane" : RegName), ("r78_lane" : RegName)],
   [("r76_left" : RegName), ("r78_left" : RegName)],
   [("r76_right" : RegName), ("r78_right" : RegName)],
   [("r76_row" : RegName), ("r78_row" : RegName)],
   [("r78_z" : RegName), ("r86_z" : RegName), ("r84_z" : RegName), ("r82_z" : RegName), ("r80_z" : RegName)],
   [("r82_lane" : RegName), ("r84_lane" : RegName)],
   [("r82_maximum" : RegName), ("r84_maximum" : RegName)],
   [("r82_row_values" : RegName), ("r84_row_values" : RegName)],
   [("r82_total" : RegName), ("r84_total" : RegName)],
   [("r82_weights" : RegName), ("r84_weights" : RegName)],
   [("r86_col" : RegName), ("r88_col" : RegName)],
   [("r86_group" : RegName), ("r88_group" : RegName)],
   [("r86_lane" : RegName), ("r88_lane" : RegName)],
   [("r86_left" : RegName), ("r88_left" : RegName)],
   [("r86_right" : RegName), ("r88_right" : RegName)],
   [("r86_row" : RegName), ("r88_row" : RegName)],
   [("r88_z" : RegName), ("r94_z" : RegName), ("r92_z" : RegName), ("r90_z" : RegName)],
   [("r92_maximum" : RegName), ("r94_maximum" : RegName)],
   [("r92_row_values" : RegName), ("r94_row_values" : RegName)],
   [("r92_total" : RegName), ("r94_total" : RegName)],
   [("r92_weights" : RegName), ("r94_weights" : RegName)],
   [("r94_col" : RegName), ("r98_col" : RegName), ("r96_col" : RegName)],
   [("r94_left" : RegName), ("r98_left" : RegName), ("r96_left" : RegName)],
   [("r94_right" : RegName), ("r98_right" : RegName), ("r96_right" : RegName)],
   [("r94_row" : RegName), ("r98_row" : RegName), ("r96_row" : RegName)],
   [("r95_col" : RegName), ("r97_col" : RegName)],
   [("r95_group" : RegName), ("r97_group" : RegName)],
   [("r95_lane" : RegName), ("r97_lane" : RegName)],
   [("r95_left" : RegName), ("r97_left" : RegName)],
   [("r95_right" : RegName), ("r97_right" : RegName)],
   [("r95_row" : RegName), ("r97_row" : RegName)],
   [("r96_group" : RegName), ("r98_group" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_10" : RegionName), ("candidate_vadd_11" : RegionName), ("candidate_vadd_12" : RegionName), ("candidate_vadd_13" : RegionName), ("candidate_vadd_14" : RegionName), ("candidate_vadd_15" : RegionName), ("candidate_vadd_16" : RegionName), ("candidate_vadd_6" : RegionName), ("candidate_vadd_7" : RegionName), ("candidate_vadd_8" : RegionName), ("candidate_vadd_9" : RegionName)],
   [("candidate_vbmm_1" : RegionName), ("candidate_vbmm_3" : RegionName)],
   [("candidate_vbmm_10" : RegionName), ("candidate_vbmm_12" : RegionName), ("candidate_vbmm_14" : RegionName), ("candidate_vbmm_16" : RegionName), ("candidate_vbmm_18" : RegionName), ("candidate_vbmm_20" : RegionName), ("candidate_vbmm_22" : RegionName), ("candidate_vbmm_2" : RegionName), ("candidate_vbmm_4" : RegionName), ("candidate_vbmm_6" : RegionName), ("candidate_vbmm_8" : RegionName)],
   [("candidate_vbmm_11" : RegionName), ("candidate_vbmm_13" : RegionName), ("candidate_vbmm_15" : RegionName), ("candidate_vbmm_17" : RegionName), ("candidate_vbmm_19" : RegionName), ("candidate_vbmm_21" : RegionName), ("candidate_vbmm_23" : RegionName), ("candidate_vbmm_9" : RegionName)],
   [("candidate_vcat_6" : RegionName), ("candidate_vcat_7" : RegionName), ("candidate_vcat_8" : RegionName)],
   [("candidate_vmul_21" : RegionName), ("candidate_vmul_23" : RegionName), ("candidate_vmul_25" : RegionName), ("candidate_vmul_27" : RegionName)],
   [("candidate_vmul_22" : RegionName), ("candidate_vmul_24" : RegionName), ("candidate_vmul_26" : RegionName), ("candidate_vmul_28" : RegionName)],
   [("candidate_vsub_4" : RegionName), ("candidate_vsub_8" : RegionName), ("candidate_vsub_6" : RegionName)],
   [("candidate_vsub_5" : RegionName), ("candidate_vsub_7" : RegionName)],
   [("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_29" : RegionName), ("candidate_vto_copy_35" : RegionName), ("candidate_vto_copy_41" : RegionName)],
   [("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_28" : RegionName), ("candidate_vto_copy_34" : RegionName), ("candidate_vto_copy_40" : RegionName)],
   [("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_30" : RegionName), ("candidate_vto_copy_36" : RegionName), ("candidate_vto_copy_42" : RegionName)],
   [("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_31" : RegionName), ("candidate_vto_copy_37" : RegionName), ("candidate_vto_copy_43" : RegionName)],
   [("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_32" : RegionName), ("candidate_vto_copy_38" : RegionName), ("candidate_vto_copy_44" : RegionName)],
   [("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_33" : RegionName), ("candidate_vto_copy_39" : RegionName), ("candidate_vto_copy_45" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_12", "candidate_vadd_13", "candidate_vadd_14", "candidate_vadd_15", "candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm_1", "candidate_vbmm_10"]

private def ports1 : List RegionName :=
  ["candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_17", "candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_2", "candidate_vbmm_20", "candidate_vbmm_21"]

private def ports2 : List RegionName :=
  ["candidate_vbmm_4", "candidate_vbmm_6", "candidate_vbmm_8", "candidate_vbmm_9", "candidate_vcat_6", "candidate_vcat_7", "candidate_vgt", "candidate_vgt_1", "candidate_vgt_2", "candidate_vmasked_fill", "candidate_vmasked_fill_1", "candidate_vmasked_fill_2"]

private def ports3 : List RegionName :=
  ["candidate_vmasked_fill_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmm_4", "candidate_vmul_21", "candidate_vmul_22", "candidate_vmul_23", "candidate_vmul_24", "candidate_vmul_25", "candidate_vmul_26", "candidate_vselect_backward", "candidate_vslice_backward"]

private def ports4 : List RegionName :=
  ["candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vslice_backward_4", "candidate_vslice_backward_5", "candidate_vslice_backward_6", "candidate_vslice_backward_7", "candidate_vslice_backward_8", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsoftmax_2", "candidate_vsoftmax_backward_data"]

private def ports5 : List RegionName :=
  ["candidate_vsoftmax_backward_data_1", "candidate_vsoftmax_backward_data_2", "candidate_vsub_6", "candidate_vsub_7", "candidate_vsub_8", "candidate_vsum_1", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27"]

private def ports6 : List RegionName :=
  ["candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vto_copy_31", "candidate_vto_copy_32", "candidate_vto_copy_33", "candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vto_copy_36", "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39"]

private def ports7 : List RegionName :=
  ["candidate_vto_copy_5", "candidate_vto_copy_6", "input1"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5 ++ ports6 ++ ports7

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

private theorem cap5 : ports5.all sameCapacity = Bool.true := by decide +kernel

private theorem cap6 : ports6.all sameCapacity = Bool.true := by decide +kernel

private theorem cap7 : ports7.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, cap5, cap6, cap7, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateSegmentSource
