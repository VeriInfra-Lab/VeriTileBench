import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.ForwardLayout
import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := ForwardLayout.donor
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_reuse_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r100_col" : RegName), ("r98_col" : RegName)],
   [("r100_lane" : RegName), ("r98_lane" : RegName)],
   [("r100_left" : RegName), ("r98_left" : RegName)],
   [("r100_right" : RegName), ("r98_right" : RegName)],
   [("r100_row" : RegName), ("r98_row" : RegName)],
   [("r100_value" : RegName), ("r98_value" : RegName), ("r96_value" : RegName), ("r94_value" : RegName), ("r92_value" : RegName), ("r90_value" : RegName), ("r88_value" : RegName), ("r86_value" : RegName), ("r84_value" : RegName), ("r82_value" : RegName), ("r80_value" : RegName), ("r78_value" : RegName), ("r76_value" : RegName), ("r74_value" : RegName), ("r72_value" : RegName), ("r70_value" : RegName), ("r68_value" : RegName), ("r66_value" : RegName), ("r64_value" : RegName), ("r62_value" : RegName), ("r60_value" : RegName), ("r112_value" : RegName), ("r110_value" : RegName), ("r108_value" : RegName), ("r106_value" : RegName), ("r104_value" : RegName), ("r102_value" : RegName)],
   [("r100_z" : RegName), ("r112_z" : RegName), ("r110_z" : RegName), ("r108_z" : RegName), ("r106_z" : RegName), ("r104_z" : RegName), ("r102_z" : RegName)],
   [("r101_value" : RegName), ("r99_value" : RegName), ("r97_value" : RegName), ("r95_value" : RegName), ("r93_value" : RegName), ("r91_value" : RegName), ("r89_value" : RegName), ("r87_value" : RegName), ("r85_value" : RegName), ("r83_value" : RegName), ("r81_value" : RegName), ("r79_value" : RegName), ("r77_value" : RegName), ("r75_value" : RegName), ("r73_value" : RegName), ("r71_value" : RegName), ("r69_value" : RegName), ("r67_value" : RegName), ("r65_value" : RegName), ("r63_value" : RegName), ("r61_value" : RegName), ("r113_value" : RegName), ("r111_value" : RegName), ("r109_value" : RegName), ("r107_value" : RegName), ("r105_value" : RegName), ("r103_value" : RegName)],
   [("r101_z" : RegName), ("r99_z" : RegName), ("r97_z" : RegName), ("r107_z" : RegName), ("r105_z" : RegName), ("r103_z" : RegName)],
   [("r105_lane" : RegName), ("r109_lane" : RegName), ("r107_lane" : RegName)],
   [("r105_maximum" : RegName), ("r107_maximum" : RegName)],
   [("r105_row_values" : RegName), ("r107_row_values" : RegName)],
   [("r105_total" : RegName), ("r107_total" : RegName)],
   [("r105_weights" : RegName), ("r107_weights" : RegName)],
   [("r107_col" : RegName), ("r109_col" : RegName)],
   [("r107_left" : RegName), ("r109_left" : RegName)],
   [("r107_right" : RegName), ("r109_right" : RegName)],
   [("r107_row" : RegName), ("r109_row" : RegName)],
   [("r108_lane" : RegName), ("r110_lane" : RegName)],
   [("r108_maximum" : RegName), ("r110_maximum" : RegName)],
   [("r108_row_values" : RegName), ("r110_row_values" : RegName)],
   [("r108_total" : RegName), ("r110_total" : RegName)],
   [("r108_weights" : RegName), ("r110_weights" : RegName)],
   [("r109_z" : RegName), ("r111_z" : RegName)],
   [("r111_col" : RegName), ("r113_col" : RegName)],
   [("r111_group" : RegName), ("r113_group" : RegName)],
   [("r111_lane" : RegName), ("r113_lane" : RegName)],
   [("r111_left" : RegName), ("r113_left" : RegName)],
   [("r111_right" : RegName), ("r113_right" : RegName)],
   [("r111_row" : RegName), ("r113_row" : RegName)],
   [("r60_col" : RegName), ("r62_col" : RegName)],
   [("r60_group" : RegName), ("r62_group" : RegName)],
   [("r60_lane" : RegName), ("r62_lane" : RegName)],
   [("r60_left" : RegName), ("r62_left" : RegName)],
   [("r60_right" : RegName), ("r62_right" : RegName)],
   [("r60_row" : RegName), ("r62_row" : RegName)],
   [("r61_z" : RegName), ("r63_z" : RegName)],
   [("r62_z" : RegName), ("r66_z" : RegName), ("r64_z" : RegName)],
   [("r63_col" : RegName), ("r65_col" : RegName)],
   [("r63_group" : RegName), ("r65_group" : RegName)],
   [("r63_lane" : RegName), ("r65_lane" : RegName)],
   [("r63_left" : RegName), ("r65_left" : RegName)],
   [("r63_right" : RegName), ("r65_right" : RegName)],
   [("r63_row" : RegName), ("r65_row" : RegName)],
   [("r65_z" : RegName), ("r75_z" : RegName), ("r73_z" : RegName), ("r71_z" : RegName), ("r69_z" : RegName), ("r67_z" : RegName)],
   [("r66_col" : RegName), ("r68_col" : RegName)],
   [("r66_lane" : RegName), ("r68_lane" : RegName)],
   [("r66_left" : RegName), ("r68_left" : RegName)],
   [("r66_right" : RegName), ("r68_right" : RegName)],
   [("r66_row" : RegName), ("r68_row" : RegName)],
   [("r68_z" : RegName), ("r82_z" : RegName), ("r80_z" : RegName), ("r78_z" : RegName), ("r76_z" : RegName), ("r74_z" : RegName), ("r72_z" : RegName), ("r70_z" : RegName)],
   [("r73_lane" : RegName), ("r77_lane" : RegName), ("r75_lane" : RegName)],
   [("r73_maximum" : RegName), ("r75_maximum" : RegName)],
   [("r73_row_values" : RegName), ("r75_row_values" : RegName)],
   [("r73_total" : RegName), ("r75_total" : RegName)],
   [("r73_weights" : RegName), ("r75_weights" : RegName)],
   [("r75_col" : RegName), ("r77_col" : RegName)],
   [("r75_left" : RegName), ("r77_left" : RegName)],
   [("r75_right" : RegName), ("r77_right" : RegName)],
   [("r75_row" : RegName), ("r77_row" : RegName)],
   [("r76_lane" : RegName), ("r78_lane" : RegName)],
   [("r76_maximum" : RegName), ("r78_maximum" : RegName)],
   [("r76_row_values" : RegName), ("r78_row_values" : RegName)],
   [("r76_total" : RegName), ("r78_total" : RegName)],
   [("r76_weights" : RegName), ("r78_weights" : RegName)],
   [("r77_z" : RegName), ("r79_z" : RegName)],
   [("r79_col" : RegName), ("r81_col" : RegName)],
   [("r79_group" : RegName), ("r81_group" : RegName)],
   [("r79_lane" : RegName), ("r81_lane" : RegName)],
   [("r79_left" : RegName), ("r81_left" : RegName)],
   [("r79_right" : RegName), ("r81_right" : RegName)],
   [("r79_row" : RegName), ("r81_row" : RegName)],
   [("r81_z" : RegName), ("r91_z" : RegName), ("r89_z" : RegName), ("r87_z" : RegName), ("r85_z" : RegName), ("r83_z" : RegName)],
   [("r82_col" : RegName), ("r84_col" : RegName)],
   [("r82_lane" : RegName), ("r84_lane" : RegName)],
   [("r82_left" : RegName), ("r84_left" : RegName)],
   [("r82_right" : RegName), ("r84_right" : RegName)],
   [("r82_row" : RegName), ("r84_row" : RegName)],
   [("r84_z" : RegName), ("r98_z" : RegName), ("r96_z" : RegName), ("r94_z" : RegName), ("r92_z" : RegName), ("r90_z" : RegName), ("r88_z" : RegName), ("r86_z" : RegName)],
   [("r89_lane" : RegName), ("r93_lane" : RegName), ("r91_lane" : RegName)],
   [("r89_maximum" : RegName), ("r91_maximum" : RegName)],
   [("r89_row_values" : RegName), ("r91_row_values" : RegName)],
   [("r89_total" : RegName), ("r91_total" : RegName)],
   [("r89_weights" : RegName), ("r91_weights" : RegName)],
   [("r91_col" : RegName), ("r93_col" : RegName)],
   [("r91_left" : RegName), ("r93_left" : RegName)],
   [("r91_right" : RegName), ("r93_right" : RegName)],
   [("r91_row" : RegName), ("r93_row" : RegName)],
   [("r92_lane" : RegName), ("r94_lane" : RegName)],
   [("r92_maximum" : RegName), ("r94_maximum" : RegName)],
   [("r92_row_values" : RegName), ("r94_row_values" : RegName)],
   [("r92_total" : RegName), ("r94_total" : RegName)],
   [("r92_weights" : RegName), ("r94_weights" : RegName)],
   [("r93_z" : RegName), ("r95_z" : RegName)],
   [("r95_col" : RegName), ("r97_col" : RegName)],
   [("r95_group" : RegName), ("r97_group" : RegName)],
   [("r95_lane" : RegName), ("r97_lane" : RegName)],
   [("r95_left" : RegName), ("r97_left" : RegName)],
   [("r95_right" : RegName), ("r97_right" : RegName)],
   [("r95_row" : RegName), ("r97_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_10" : RegionName), ("candidate_vadd_11" : RegionName), ("candidate_vadd_12" : RegionName), ("candidate_vcat_5" : RegionName), ("candidate_vadd_6" : RegionName), ("candidate_vadd_7" : RegionName), ("candidate_vadd_8" : RegionName), ("candidate_vadd_9" : RegionName)],
   [("candidate_vadd_5" : RegionName), ("candidate_vcat_4" : RegionName)],
   [("candidate_vbmm" : RegionName), ("candidate_vbmm_2" : RegionName), ("candidate_vbmm_4" : RegionName), ("candidate_vbmm_6" : RegionName)],
   [("candidate_vbmm_1" : RegionName), ("candidate_vbmm_3" : RegionName), ("candidate_vbmm_5" : RegionName)],
   [("candidate_vcat_10" : RegionName), ("candidate_vcat_11" : RegionName)],
   [("candidate_vcat_6" : RegionName), ("candidate_vcat_7" : RegionName), ("candidate_vcat_8" : RegionName)],
   [("candidate_vmul_21" : RegionName), ("candidate_vmul_23" : RegionName), ("candidate_vmul_25" : RegionName)],
   [("candidate_vmul_22" : RegionName), ("candidate_vmul_24" : RegionName)],
   [("candidate_vsub_4" : RegionName), ("candidate_vsub_8" : RegionName), ("candidate_vsub_6" : RegionName)],
   [("candidate_vsub_5" : RegionName), ("candidate_vsub_7" : RegionName)],
   [("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_5" : RegionName)],
   [("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_31" : RegionName), ("candidate_vto_copy_38" : RegionName)],
   [("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_29" : RegionName), ("candidate_vto_copy_36" : RegionName), ("candidate_vto_copy_43" : RegionName)],
   [("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_30" : RegionName), ("candidate_vto_copy_37" : RegionName)],
   [("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_32" : RegionName), ("candidate_vto_copy_39" : RegionName)],
   [("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_33" : RegionName), ("candidate_vto_copy_40" : RegionName)],
   [("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_34" : RegionName), ("candidate_vto_copy_41" : RegionName)],
   [("candidate_vto_copy_28" : RegionName), ("candidate_vto_copy_35" : RegionName), ("candidate_vto_copy_42" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vbmm_4", "candidate_vcat_4", "candidate_vcat_5", "candidate_vcat_6"]

private def ports1 : List RegionName :=
  ["candidate_vcat_7", "candidate_vgt", "candidate_vgt_1", "candidate_vgt_2", "candidate_vlogsumexp", "candidate_vlogsumexp_1", "candidate_vlogsumexp_2", "candidate_vmasked_fill", "candidate_vmasked_fill_1", "candidate_vmasked_fill_2", "candidate_vmm_1", "candidate_vmm_3", "candidate_vmm_4", "candidate_vmm_5"]

private def ports2 : List RegionName :=
  ["candidate_vmm_6", "candidate_vmm_7", "candidate_vmm_8", "candidate_vmul_21", "candidate_vmul_22", "candidate_vmul_23", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsoftmax_2", "candidate_vsub_6", "candidate_vsub_7", "candidate_vsub_8", "candidate_vto_copy_21", "candidate_vto_copy_22"]

private def ports3 : List RegionName :=
  ["candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vto_copy_31", "candidate_vto_copy_32", "candidate_vto_copy_33", "candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vto_copy_36"]

private def ports4 : List RegionName :=
  ["candidate_vto_copy_5"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateForwardSource
