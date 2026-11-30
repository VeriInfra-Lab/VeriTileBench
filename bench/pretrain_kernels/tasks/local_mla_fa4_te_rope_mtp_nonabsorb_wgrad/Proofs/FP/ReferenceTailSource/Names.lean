import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_wgrad.ReferenceTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_wgrad.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r37_value" : RegName), ("r40_value" : RegName), ("r43_value" : RegName), ("r46_value" : RegName), ("r49_value" : RegName), ("r52_value" : RegName), ("r55_value" : RegName), ("r58_value" : RegName), ("r61_value" : RegName), ("r64_value" : RegName), ("r67_value" : RegName), ("r70_value" : RegName), ("r73_value" : RegName), ("r76_value" : RegName), ("r79_value" : RegName), ("r82_value" : RegName), ("r85_value" : RegName), ("r88_value" : RegName), ("r91_value" : RegName)],
   [("r37_z" : RegName), ("r40_z" : RegName), ("r43_z" : RegName), ("r46_z" : RegName), ("r49_z" : RegName), ("r52_z" : RegName), ("r55_z" : RegName), ("r58_z" : RegName), ("r61_z" : RegName), ("r64_z" : RegName), ("r67_z" : RegName), ("r70_z" : RegName), ("r73_z" : RegName), ("r76_z" : RegName), ("r79_z" : RegName), ("r82_z" : RegName)],
   [("r38_col" : RegName), ("r41_col" : RegName)],
   [("r38_lane" : RegName), ("r41_lane" : RegName), ("r44_lane" : RegName)],
   [("r38_left" : RegName), ("r41_left" : RegName)],
   [("r38_right" : RegName), ("r41_right" : RegName)],
   [("r38_row" : RegName), ("r41_row" : RegName)],
   [("r38_value" : RegName), ("r41_value" : RegName), ("r44_value" : RegName), ("r47_value" : RegName), ("r50_value" : RegName), ("r53_value" : RegName), ("r56_value" : RegName), ("r59_value" : RegName), ("r62_value" : RegName), ("r65_value" : RegName), ("r68_value" : RegName), ("r71_value" : RegName), ("r74_value" : RegName), ("r77_value" : RegName), ("r80_value" : RegName), ("r83_value" : RegName), ("r86_value" : RegName), ("r89_value" : RegName), ("r92_value" : RegName)],
   [("r39_value" : RegName), ("r42_value" : RegName), ("r45_value" : RegName), ("r48_value" : RegName), ("r51_value" : RegName), ("r54_value" : RegName), ("r57_value" : RegName), ("r60_value" : RegName), ("r63_value" : RegName), ("r66_value" : RegName), ("r69_value" : RegName), ("r72_value" : RegName), ("r75_value" : RegName), ("r78_value" : RegName), ("r81_value" : RegName), ("r84_value" : RegName), ("r87_value" : RegName), ("r90_value" : RegName)],
   [("r39_z" : RegName), ("r42_z" : RegName), ("r45_z" : RegName), ("r48_z" : RegName)],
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
   [("r83_z" : RegName), ("r86_z" : RegName), ("r89_z" : RegName)],
   [("r84_dot_grad" : RegName), ("r87_dot_grad" : RegName)],
   [("r84_row_grad" : RegName), ("r87_row_grad" : RegName)],
   [("r84_row_values" : RegName), ("r87_row_values" : RegName)],
   [("r84_weighted" : RegName), ("r87_weighted" : RegName)],
   [("r84_z" : RegName), ("r87_z" : RegName)],
   [("r85_z" : RegName), ("r88_z" : RegName), ("r91_z" : RegName)],
   [("r87_col" : RegName), ("r90_col" : RegName)],
   [("r87_group" : RegName), ("r90_group" : RegName)],
   [("r87_left" : RegName), ("r90_left" : RegName)],
   [("r87_right" : RegName), ("r90_right" : RegName)],
   [("r87_row" : RegName), ("r90_row" : RegName)],
   [("r89_col" : RegName), ("r92_col" : RegName)],
   [("r89_lane" : RegName), ("r92_lane" : RegName)],
   [("r89_left" : RegName), ("r92_left" : RegName)],
   [("r89_right" : RegName), ("r92_right" : RegName)],
   [("r89_row" : RegName), ("r92_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("vadd_2" : RegionName), ("vadd_3" : RegionName), ("vadd_4" : RegionName), ("vadd_5" : RegionName), ("vadd_6" : RegionName), ("vadd_7" : RegionName)],
   [("vbmm" : RegionName), ("vbmm_2" : RegionName), ("vbmm_4" : RegionName), ("vbmm_6" : RegionName)],
   [("vbmm_3" : RegionName), ("vbmm_5" : RegionName)],
   [("vcat_4" : RegionName), ("vcat_5" : RegionName), ("vcat_6" : RegionName), ("vcat_7" : RegionName), ("vcat_8" : RegionName), ("vcat_9" : RegionName)],
   [("vmul_10" : RegionName), ("vmul_14" : RegionName), ("vmul_18" : RegionName), ("vmul_22" : RegionName), ("vmul_26" : RegionName)],
   [("vmul_11" : RegionName), ("vmul_15" : RegionName), ("vmul_19" : RegionName), ("vmul_23" : RegionName)],
   [("vmul_12" : RegionName), ("vmul_16" : RegionName), ("vmul_20" : RegionName), ("vmul_24" : RegionName)],
   [("vmul_13" : RegionName), ("vmul_17" : RegionName), ("vmul_21" : RegionName), ("vmul_25" : RegionName), ("vmul_9" : RegionName)],
   [("vpow_2" : RegionName), ("vpow_3" : RegionName), ("vpow_4" : RegionName)],
   [("vto_copy_14" : RegionName), ("vto_copy_17" : RegionName)],
   [("vto_copy_15" : RegionName), ("vto_copy_18" : RegionName), ("vto_copy_20" : RegionName), ("vto_copy_22" : RegionName), ("vto_copy_24" : RegionName), ("vto_copy_26" : RegionName), ("vto_copy_28" : RegionName)],
   [("vto_copy_19" : RegionName), ("vto_copy_21" : RegionName), ("vto_copy_23" : RegionName), ("vto_copy_25" : RegionName), ("vto_copy_27" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["input0", "input1", "out", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vbmm", "vbmm_2", "vbmm_3", "vbmm_4"]

private def ports1 : List RegionName :=
  ["vcat_4", "vcat_5", "vcat_6", "vcat_7", "vcat_8", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmm_5"]

private def ports2 : List RegionName :=
  ["vmm_6", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_20"]

private def ports3 : List RegionName :=
  ["vmul_21", "vmul_22", "vmul_5", "vmul_9", "vpow_2", "vpow_3", "vrsqrt", "vrsqrt_1", "vsoftmax", "vsoftmax_backward_data", "vsub_4", "vsub_5"]

private def ports4 : List RegionName :=
  ["vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_15", "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_24"]

private def ports5 : List RegionName :=
  ["vto_copy_25", "vto_copy_26", "vto_copy_3", "vto_copy_4", "vto_copy_6", "vwhere"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

private theorem cap5 : ports5.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, cap5, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_wgrad.ReferenceTailSource
