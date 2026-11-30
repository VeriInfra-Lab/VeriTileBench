import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.CandidateReverseSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_wgrad.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_wgrad.WitnessInput.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r100_value" : RegName), ("r109_value" : RegName), ("r55_value" : RegName), ("r64_value" : RegName), ("r73_value" : RegName), ("r82_value" : RegName), ("r91_value" : RegName)],
   [("r100_z" : RegName), ("r109_z" : RegName), ("r82_z" : RegName), ("r91_z" : RegName)],
   [("r101_value" : RegName), ("r56_value" : RegName), ("r65_value" : RegName), ("r74_value" : RegName), ("r83_value" : RegName), ("r92_value" : RegName)],
   [("r101_z" : RegName), ("r83_z" : RegName), ("r92_z" : RegName)],
   [("r102_value" : RegName), ("r57_value" : RegName), ("r66_value" : RegName), ("r75_value" : RegName), ("r84_value" : RegName), ("r93_value" : RegName)],
   [("r102_z" : RegName), ("r93_z" : RegName)],
   [("r103_value" : RegName), ("r58_value" : RegName), ("r67_value" : RegName), ("r76_value" : RegName), ("r85_value" : RegName), ("r94_value" : RegName)],
   [("r103_z" : RegName), ("r94_z" : RegName)],
   [("r104_value" : RegName), ("r59_value" : RegName), ("r68_value" : RegName), ("r77_value" : RegName), ("r86_value" : RegName), ("r95_value" : RegName)],
   [("r104_z" : RegName), ("r59_z" : RegName), ("r68_z" : RegName), ("r77_z" : RegName), ("r86_z" : RegName), ("r95_z" : RegName)],
   [("r105_col" : RegName), ("r96_col" : RegName)],
   [("r105_group" : RegName), ("r96_group" : RegName)],
   [("r105_lane" : RegName), ("r87_lane" : RegName), ("r96_lane" : RegName)],
   [("r105_left" : RegName), ("r96_left" : RegName)],
   [("r105_right" : RegName), ("r96_right" : RegName)],
   [("r105_row" : RegName), ("r96_row" : RegName)],
   [("r105_value" : RegName), ("r60_value" : RegName), ("r69_value" : RegName), ("r78_value" : RegName), ("r87_value" : RegName), ("r96_value" : RegName)],
   [("r106_col" : RegName), ("r97_col" : RegName)],
   [("r106_group" : RegName), ("r97_group" : RegName)],
   [("r106_lane" : RegName), ("r97_lane" : RegName)],
   [("r106_left" : RegName), ("r97_left" : RegName)],
   [("r106_right" : RegName), ("r97_right" : RegName)],
   [("r106_row" : RegName), ("r97_row" : RegName)],
   [("r106_value" : RegName), ("r61_value" : RegName), ("r70_value" : RegName), ("r79_value" : RegName), ("r88_value" : RegName), ("r97_value" : RegName)],
   [("r107_value" : RegName), ("r53_value" : RegName), ("r62_value" : RegName), ("r71_value" : RegName), ("r80_value" : RegName), ("r89_value" : RegName), ("r98_value" : RegName)],
   [("r107_z" : RegName), ("r89_z" : RegName), ("r98_z" : RegName)],
   [("r108_value" : RegName), ("r54_value" : RegName), ("r63_value" : RegName), ("r72_value" : RegName), ("r81_value" : RegName), ("r90_value" : RegName), ("r99_value" : RegName)],
   [("r108_z" : RegName), ("r99_z" : RegName)],
   [("r53_z" : RegName), ("r62_z" : RegName), ("r71_z" : RegName), ("r80_z" : RegName)],
   [("r54_z" : RegName), ("r63_z" : RegName), ("r72_z" : RegName), ("r81_z" : RegName), ("r90_z" : RegName)],
   [("r55_col" : RegName), ("r64_col" : RegName)],
   [("r55_group" : RegName), ("r64_group" : RegName)],
   [("r55_lane" : RegName), ("r64_lane" : RegName)],
   [("r55_left" : RegName), ("r64_left" : RegName)],
   [("r55_right" : RegName), ("r64_right" : RegName)],
   [("r55_row" : RegName), ("r64_row" : RegName)],
   [("r56_z" : RegName), ("r65_z" : RegName)],
   [("r57_z" : RegName), ("r66_z" : RegName), ("r75_z" : RegName)],
   [("r58_z" : RegName), ("r67_z" : RegName), ("r76_z" : RegName), ("r85_z" : RegName)],
   [("r60_z" : RegName), ("r69_z" : RegName), ("r78_z" : RegName), ("r87_z" : RegName), ("r96_z" : RegName)],
   [("r61_lane" : RegName), ("r70_lane" : RegName)],
   [("r61_maximum" : RegName), ("r70_maximum" : RegName)],
   [("r61_row_values" : RegName), ("r70_row_values" : RegName)],
   [("r61_total" : RegName), ("r70_total" : RegName)],
   [("r61_weights" : RegName), ("r70_weights" : RegName)],
   [("r61_z" : RegName), ("r70_z" : RegName), ("r79_z" : RegName), ("r88_z" : RegName), ("r97_z" : RegName)],
   [("r64_z" : RegName), ("r73_z" : RegName)],
   [("r65_col" : RegName), ("r74_col" : RegName), ("r83_col" : RegName)],
   [("r65_group" : RegName), ("r74_group" : RegName), ("r83_group" : RegName)],
   [("r65_lane" : RegName), ("r74_lane" : RegName), ("r83_lane" : RegName)],
   [("r65_left" : RegName), ("r74_left" : RegName), ("r83_left" : RegName)],
   [("r65_right" : RegName), ("r74_right" : RegName), ("r83_right" : RegName)],
   [("r65_row" : RegName), ("r74_row" : RegName), ("r83_row" : RegName)],
   [("r71_lane" : RegName), ("r80_lane" : RegName), ("r89_lane" : RegName)],
   [("r71_maximum" : RegName), ("r80_maximum" : RegName)],
   [("r71_row_values" : RegName), ("r80_row_values" : RegName)],
   [("r71_total" : RegName), ("r80_total" : RegName)],
   [("r71_weights" : RegName), ("r80_weights" : RegName)],
   [("r73_col" : RegName), ("r82_col" : RegName)],
   [("r73_lane" : RegName), ("r82_lane" : RegName)],
   [("r73_left" : RegName), ("r82_left" : RegName)],
   [("r73_right" : RegName), ("r82_right" : RegName)],
   [("r73_row" : RegName), ("r82_row" : RegName)],
   [("r75_col" : RegName), ("r84_col" : RegName), ("r93_col" : RegName)],
   [("r75_group" : RegName), ("r84_group" : RegName), ("r93_group" : RegName)],
   [("r75_lane" : RegName), ("r84_lane" : RegName), ("r93_lane" : RegName)],
   [("r75_left" : RegName), ("r84_left" : RegName), ("r93_left" : RegName)],
   [("r75_right" : RegName), ("r84_right" : RegName), ("r93_right" : RegName)],
   [("r75_row" : RegName), ("r84_row" : RegName), ("r93_row" : RegName)],
   [("r77_dot_grad" : RegName), ("r86_dot_grad" : RegName)],
   [("r77_lane" : RegName), ("r86_lane" : RegName)],
   [("r77_row_grad" : RegName), ("r86_row_grad" : RegName)],
   [("r77_row_values" : RegName), ("r86_row_values" : RegName)],
   [("r77_weighted" : RegName), ("r86_weighted" : RegName)],
   [("r80_col" : RegName), ("r89_col" : RegName)],
   [("r80_group" : RegName), ("r89_group" : RegName)],
   [("r80_left" : RegName), ("r89_left" : RegName)],
   [("r80_right" : RegName), ("r89_right" : RegName)],
   [("r80_row" : RegName), ("r89_row" : RegName)],
   [("r85_col" : RegName), ("r94_col" : RegName)],
   [("r85_group" : RegName), ("r94_group" : RegName)],
   [("r85_lane" : RegName), ("r94_lane" : RegName)],
   [("r85_left" : RegName), ("r94_left" : RegName)],
   [("r85_right" : RegName), ("r94_right" : RegName)],
   [("r85_row" : RegName), ("r94_row" : RegName)],
   [("r87_dot_grad" : RegName), ("r96_dot_grad" : RegName)],
   [("r87_row_grad" : RegName), ("r96_row_grad" : RegName)],
   [("r87_row_values" : RegName), ("r96_row_values" : RegName)],
   [("r87_weighted" : RegName), ("r96_weighted" : RegName)],
   [("r90_col" : RegName), ("r99_col" : RegName)],
   [("r90_group" : RegName), ("r99_group" : RegName)],
   [("r90_lane" : RegName), ("r99_lane" : RegName)],
   [("r90_left" : RegName), ("r99_left" : RegName)],
   [("r90_right" : RegName), ("r99_right" : RegName)],
   [("r90_row" : RegName), ("r99_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vbmm_1" : RegionName), ("candidate_vbmm_3" : RegionName)],
   [("candidate_vbmm_10" : RegionName), ("candidate_vbmm_12" : RegionName), ("candidate_vbmm_14" : RegionName), ("candidate_vbmm_2" : RegionName), ("candidate_vbmm_4" : RegionName), ("candidate_vbmm_6" : RegionName), ("candidate_vbmm_8" : RegionName)],
   [("candidate_vbmm_11" : RegionName), ("candidate_vbmm_13" : RegionName), ("candidate_vbmm_15" : RegionName), ("candidate_vbmm_7" : RegionName), ("candidate_vbmm_9" : RegionName)],
   [("candidate_vmul_19" : RegionName), ("candidate_vmul_23" : RegionName)],
   [("candidate_vmul_20" : RegionName), ("candidate_vmul_24" : RegionName)],
   [("candidate_vmul_21" : RegionName), ("candidate_vmul_25" : RegionName)],
   [("candidate_vmul_22" : RegionName), ("candidate_vmul_26" : RegionName)],
   [("candidate_vsub" : RegionName), ("candidate_vsub_2" : RegionName)],
   [("candidate_vsub_1" : RegionName), ("candidate_vsub_3" : RegionName)],
   [("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_32" : RegionName)],
   [("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_29" : RegionName), ("candidate_vto_copy_37" : RegionName)],
   [("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_30" : RegionName), ("candidate_vto_copy_38" : RegionName)],
   [("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_31" : RegionName)],
   [("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_33" : RegionName)],
   [("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_34" : RegionName)],
   [("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_35" : RegionName)],
   [("candidate_vto_copy_28" : RegionName), ("candidate_vto_copy_36" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm_1", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_2", "candidate_vbmm_4"]

private def ports1 : List RegionName :=
  ["candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8", "candidate_vbmm_9", "candidate_vcat_2", "candidate_vcat_3", "candidate_vgt", "candidate_vgt_1", "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5"]

private def ports2 : List RegionName :=
  ["candidate_vmm_4", "candidate_vmul_19", "candidate_vmul_20", "candidate_vmul_21", "candidate_vmul_22", "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vslice_backward_4", "candidate_vslice_backward_5", "candidate_vsoftmax"]

private def ports3 : List RegionName :=
  ["candidate_vsoftmax_1", "candidate_vsoftmax_backward_data", "candidate_vsoftmax_backward_data_1", "candidate_vsub_2", "candidate_vsub_3", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26"]

private def ports4 : List RegionName :=
  ["candidate_vto_copy_27", "candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vto_copy_6", "input1", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.CandidateReverseSource
