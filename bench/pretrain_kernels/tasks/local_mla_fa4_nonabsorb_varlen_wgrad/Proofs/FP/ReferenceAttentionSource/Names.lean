import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r38_col" : RegName), ("r41_col" : RegName)),
   (("r38_lane" : RegName), ("r44_lane" : RegName)),
   (("r38_left" : RegName), ("r41_left" : RegName)),
   (("r38_right" : RegName), ("r41_right" : RegName)),
   (("r38_row" : RegName), ("r41_row" : RegName)),
   (("r38_value" : RegName), ("r80_value" : RegName)),
   (("r39_value" : RegName), ("r81_value" : RegName)),
   (("r39_z" : RegName), ("r48_z" : RegName)),
   (("r40_value" : RegName), ("r82_value" : RegName)),
   (("r40_z" : RegName), ("r82_z" : RegName)),
   (("r41_col" : RegName), ("r38_col" : RegName)),
   (("r41_lane" : RegName), ("r38_lane" : RegName)),
   (("r41_left" : RegName), ("r38_left" : RegName)),
   (("r41_right" : RegName), ("r38_right" : RegName)),
   (("r41_row" : RegName), ("r38_row" : RegName)),
   (("r41_value" : RegName), ("r38_value" : RegName)),
   (("r41_z" : RegName), ("r47_z" : RegName)),
   (("r42_value" : RegName), ("r39_value" : RegName)),
   (("r42_z" : RegName), ("r39_z" : RegName)),
   (("r43_value" : RegName), ("r40_value" : RegName)),
   (("r43_z" : RegName), ("r40_z" : RegName)),
   (("r44_lane" : RegName), ("r41_lane" : RegName)),
   (("r44_value" : RegName), ("r41_value" : RegName)),
   (("r44_z" : RegName), ("r41_z" : RegName)),
   (("r45_value" : RegName), ("r42_value" : RegName)),
   (("r45_z" : RegName), ("r42_z" : RegName)),
   (("r46_value" : RegName), ("r43_value" : RegName)),
   (("r46_z" : RegName), ("r43_z" : RegName)),
   (("r47_col" : RegName), ("r50_col" : RegName)),
   (("r47_lane" : RegName), ("r50_lane" : RegName)),
   (("r47_left" : RegName), ("r50_left" : RegName)),
   (("r47_right" : RegName), ("r50_right" : RegName)),
   (("r47_row" : RegName), ("r50_row" : RegName)),
   (("r47_value" : RegName), ("r44_value" : RegName)),
   (("r47_z" : RegName), ("r44_z" : RegName)),
   (("r48_col" : RegName), ("r51_col" : RegName)),
   (("r48_lane" : RegName), ("r54_lane" : RegName)),
   (("r48_left" : RegName), ("r51_left" : RegName)),
   (("r48_right" : RegName), ("r51_right" : RegName)),
   (("r48_row" : RegName), ("r51_row" : RegName)),
   (("r48_value" : RegName), ("r45_value" : RegName)),
   (("r48_z" : RegName), ("r45_z" : RegName)),
   (("r49_value" : RegName), ("r46_value" : RegName)),
   (("r49_z" : RegName), ("r46_z" : RegName)),
   (("r50_col" : RegName), ("r47_col" : RegName)),
   (("r50_lane" : RegName), ("r47_lane" : RegName)),
   (("r50_left" : RegName), ("r47_left" : RegName)),
   (("r50_right" : RegName), ("r47_right" : RegName)),
   (("r50_row" : RegName), ("r47_row" : RegName)),
   (("r50_value" : RegName), ("r47_value" : RegName)),
   (("r50_z" : RegName), ("r74_z" : RegName)),
   (("r51_col" : RegName), ("r48_col" : RegName)),
   (("r51_lane" : RegName), ("r48_lane" : RegName)),
   (("r51_left" : RegName), ("r48_left" : RegName)),
   (("r51_right" : RegName), ("r48_right" : RegName)),
   (("r51_row" : RegName), ("r48_row" : RegName)),
   (("r51_value" : RegName), ("r48_value" : RegName)),
   (("r51_z" : RegName), ("r57_z" : RegName)),
   (("r52_value" : RegName), ("r49_value" : RegName)),
   (("r52_z" : RegName), ("r49_z" : RegName)),
   (("r53_value" : RegName), ("r50_value" : RegName)),
   (("r53_z" : RegName), ("r50_z" : RegName)),
   (("r54_lane" : RegName), ("r51_lane" : RegName)),
   (("r54_value" : RegName), ("r51_value" : RegName)),
   (("r54_z" : RegName), ("r51_z" : RegName)),
   (("r55_value" : RegName), ("r52_value" : RegName)),
   (("r55_z" : RegName), ("r52_z" : RegName)),
   (("r56_value" : RegName), ("r53_value" : RegName)),
   (("r56_z" : RegName), ("r53_z" : RegName)),
   (("r57_col" : RegName), ("r60_col" : RegName)),
   (("r57_lane" : RegName), ("r60_lane" : RegName)),
   (("r57_left" : RegName), ("r60_left" : RegName)),
   (("r57_right" : RegName), ("r60_right" : RegName)),
   (("r57_row" : RegName), ("r60_row" : RegName)),
   (("r57_value" : RegName), ("r54_value" : RegName)),
   (("r57_z" : RegName), ("r54_z" : RegName)),
   (("r58_value" : RegName), ("r55_value" : RegName)),
   (("r58_z" : RegName), ("r55_z" : RegName)),
   (("r59_value" : RegName), ("r56_value" : RegName)),
   (("r59_z" : RegName), ("r56_z" : RegName)),
   (("r60_col" : RegName), ("r57_col" : RegName)),
   (("r60_lane" : RegName), ("r57_lane" : RegName)),
   (("r60_left" : RegName), ("r57_left" : RegName)),
   (("r60_right" : RegName), ("r57_right" : RegName)),
   (("r60_row" : RegName), ("r57_row" : RegName)),
   (("r60_value" : RegName), ("r57_value" : RegName)),
   (("r60_z" : RegName), ("r81_z" : RegName)),
   (("r61_value" : RegName), ("r58_value" : RegName)),
   (("r61_z" : RegName), ("r58_z" : RegName)),
   (("r62_value" : RegName), ("r59_value" : RegName)),
   (("r62_z" : RegName), ("r59_z" : RegName)),
   (("r63_value" : RegName), ("r60_value" : RegName)),
   (("r63_z" : RegName), ("r60_z" : RegName)),
   (("r64_value" : RegName), ("r61_value" : RegName)),
   (("r64_z" : RegName), ("r61_z" : RegName)),
   (("r65_value" : RegName), ("r62_value" : RegName)),
   (("r65_z" : RegName), ("r62_z" : RegName)),
   (("r66_value" : RegName), ("r63_value" : RegName)),
   (("r66_z" : RegName), ("r63_z" : RegName)),
   (("r67_value" : RegName), ("r64_value" : RegName)),
   (("r67_z" : RegName), ("r64_z" : RegName)),
   (("r68_value" : RegName), ("r65_value" : RegName)),
   (("r68_z" : RegName), ("r65_z" : RegName)),
   (("r69_value" : RegName), ("r66_value" : RegName)),
   (("r69_z" : RegName), ("r66_z" : RegName)),
   (("r70_value" : RegName), ("r67_value" : RegName)),
   (("r70_z" : RegName), ("r67_z" : RegName)),
   (("r71_value" : RegName), ("r68_value" : RegName)),
   (("r71_z" : RegName), ("r68_z" : RegName)),
   (("r72_value" : RegName), ("r69_value" : RegName)),
   (("r72_z" : RegName), ("r69_z" : RegName)),
   (("r73_value" : RegName), ("r70_value" : RegName)),
   (("r73_z" : RegName), ("r70_z" : RegName)),
   (("r74_col" : RegName), ("r77_col" : RegName)),
   (("r74_group" : RegName), ("r77_group" : RegName)),
   (("r74_lane" : RegName), ("r77_lane" : RegName)),
   (("r74_left" : RegName), ("r77_left" : RegName)),
   (("r74_right" : RegName), ("r77_right" : RegName)),
   (("r74_row" : RegName), ("r77_row" : RegName)),
   (("r74_value" : RegName), ("r71_value" : RegName)),
   (("r74_z" : RegName), ("r71_z" : RegName)),
   (("r75_value" : RegName), ("r72_value" : RegName)),
   (("r75_z" : RegName), ("r72_z" : RegName)),
   (("r76_value" : RegName), ("r73_value" : RegName)),
   (("r76_z" : RegName), ("r73_z" : RegName)),
   (("r77_col" : RegName), ("r74_col" : RegName)),
   (("r77_group" : RegName), ("r74_group" : RegName)),
   (("r77_lane" : RegName), ("r74_lane" : RegName)),
   (("r77_left" : RegName), ("r74_left" : RegName)),
   (("r77_right" : RegName), ("r74_right" : RegName)),
   (("r77_row" : RegName), ("r74_row" : RegName)),
   (("r77_value" : RegName), ("r74_value" : RegName)),
   (("r77_z" : RegName), ("r80_z" : RegName)),
   (("r78_lane" : RegName), ("r81_lane" : RegName)),
   (("r78_maximum" : RegName), ("r81_maximum" : RegName)),
   (("r78_row_values" : RegName), ("r81_row_values" : RegName)),
   (("r78_total" : RegName), ("r81_total" : RegName)),
   (("r78_value" : RegName), ("r75_value" : RegName)),
   (("r78_weights" : RegName), ("r81_weights" : RegName)),
   (("r78_z" : RegName), ("r75_z" : RegName)),
   (("r79_value" : RegName), ("r76_value" : RegName)),
   (("r79_z" : RegName), ("r76_z" : RegName)),
   (("r80_value" : RegName), ("r77_value" : RegName)),
   (("r80_z" : RegName), ("r77_z" : RegName)),
   (("r81_lane" : RegName), ("r78_lane" : RegName)),
   (("r81_maximum" : RegName), ("r78_maximum" : RegName)),
   (("r81_row_values" : RegName), ("r78_row_values" : RegName)),
   (("r81_total" : RegName), ("r78_total" : RegName)),
   (("r81_value" : RegName), ("r78_value" : RegName)),
   (("r81_weights" : RegName), ("r78_weights" : RegName)),
   (("r81_z" : RegName), ("r78_z" : RegName)),
   (("r82_value" : RegName), ("r79_value" : RegName)),
   (("r82_z" : RegName), ("r79_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("vadd_2" : RegionName), ("vadd_7" : RegionName)),
   (("vadd_3" : RegionName), ("vadd_2" : RegionName)),
   (("vadd_4" : RegionName), ("vadd_3" : RegionName)),
   (("vadd_5" : RegionName), ("vadd_4" : RegionName)),
   (("vadd_6" : RegionName), ("vadd_5" : RegionName)),
   (("vadd_7" : RegionName), ("vadd_6" : RegionName)),
   (("vbmm" : RegionName), ("vbmm_2" : RegionName)),
   (("vbmm_2" : RegionName), ("vbmm" : RegionName)),
   (("vcat_4" : RegionName), ("vcat_8" : RegionName)),
   (("vcat_5" : RegionName), ("vcat_4" : RegionName)),
   (("vcat_6" : RegionName), ("vcat_5" : RegionName)),
   (("vcat_7" : RegionName), ("vcat_6" : RegionName)),
   (("vcat_8" : RegionName), ("vcat_7" : RegionName)),
   (("vmul_10" : RegionName), ("vmul_22" : RegionName)),
   (("vmul_11" : RegionName), ("vmul_23" : RegionName)),
   (("vmul_12" : RegionName), ("vmul_24" : RegionName)),
   (("vmul_13" : RegionName), ("vmul_9" : RegionName)),
   (("vmul_14" : RegionName), ("vmul_10" : RegionName)),
   (("vmul_15" : RegionName), ("vmul_11" : RegionName)),
   (("vmul_16" : RegionName), ("vmul_12" : RegionName)),
   (("vmul_17" : RegionName), ("vmul_13" : RegionName)),
   (("vmul_18" : RegionName), ("vmul_14" : RegionName)),
   (("vmul_19" : RegionName), ("vmul_15" : RegionName)),
   (("vmul_20" : RegionName), ("vmul_16" : RegionName)),
   (("vmul_21" : RegionName), ("vmul_17" : RegionName)),
   (("vmul_22" : RegionName), ("vmul_18" : RegionName)),
   (("vmul_23" : RegionName), ("vmul_19" : RegionName)),
   (("vmul_24" : RegionName), ("vmul_20" : RegionName)),
   (("vmul_25" : RegionName), ("vmul_21" : RegionName)),
   (("vmul_9" : RegionName), ("vmul_25" : RegionName)),
   (("vpow_2" : RegionName), ("vpow_4" : RegionName)),
   (("vpow_3" : RegionName), ("vpow_2" : RegionName)),
   (("vpow_4" : RegionName), ("vpow_3" : RegionName)),
   (("vto_copy_14" : RegionName), ("vto_copy_17" : RegionName)),
   (("vto_copy_15" : RegionName), ("vto_copy_5" : RegionName)),
   (("vto_copy_17" : RegionName), ("vto_copy_14" : RegionName)),
   (("vto_copy_18" : RegionName), ("vto_copy_15" : RegionName)),
   (("vto_copy_19" : RegionName), ("vto_copy_25" : RegionName)),
   (("vto_copy_20" : RegionName), ("vto_copy_19" : RegionName)),
   (("vto_copy_21" : RegionName), ("vto_copy_20" : RegionName)),
   (("vto_copy_22" : RegionName), ("vto_copy_21" : RegionName)),
   (("vto_copy_23" : RegionName), ("vto_copy_22" : RegionName)),
   (("vto_copy_24" : RegionName), ("vto_copy_23" : RegionName)),
   (("vto_copy_25" : RegionName), ("vto_copy_24" : RegionName)),
   (("vto_copy_5" : RegionName), ("vto_copy_18" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["input0", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vadd_7", "vbmm_2", "vcat_5", "vcat_6", "vcat_7", "vcat_8", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_20", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vmul_25", "vpow_3", "vpow_4", "vrsqrt", "vrsqrt_1", "vsoftmax", "vsub_4", "vsub_5", "vto_copy", "vto_copy_1", "vto_copy_17", "vto_copy_18", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vwhere"]

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceAttentionSource
