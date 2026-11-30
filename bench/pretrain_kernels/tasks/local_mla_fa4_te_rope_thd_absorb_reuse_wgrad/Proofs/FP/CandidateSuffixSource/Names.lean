import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateSuffixSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_reuse_varlen_wgrad.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_reuse_varlen_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r117_value" : RegName), ("r191_value" : RegName), ("r189_value" : RegName), ("r187_value" : RegName), ("r185_value" : RegName), ("r183_value" : RegName), ("r181_value" : RegName), ("r179_value" : RegName), ("r177_value" : RegName), ("r175_value" : RegName), ("r173_value" : RegName), ("r171_value" : RegName), ("r169_value" : RegName), ("r167_value" : RegName), ("r165_value" : RegName), ("r163_value" : RegName), ("r161_value" : RegName), ("r159_value" : RegName), ("r157_value" : RegName), ("r155_value" : RegName), ("r153_value" : RegName), ("r151_value" : RegName), ("r149_value" : RegName), ("r147_value" : RegName), ("r145_value" : RegName), ("r143_value" : RegName), ("r141_value" : RegName), ("r139_value" : RegName), ("r137_value" : RegName), ("r135_value" : RegName), ("r133_value" : RegName), ("r131_value" : RegName), ("r129_value" : RegName), ("r127_value" : RegName), ("r125_value" : RegName), ("r123_value" : RegName), ("r121_value" : RegName), ("r119_value" : RegName)],
   [("r117_z" : RegName), ("r135_z" : RegName), ("r133_z" : RegName), ("r131_z" : RegName), ("r129_z" : RegName), ("r127_z" : RegName), ("r125_z" : RegName), ("r123_z" : RegName), ("r121_z" : RegName), ("r119_z" : RegName)],
   [("r118_value" : RegName), ("r192_value" : RegName), ("r190_value" : RegName), ("r188_value" : RegName), ("r186_value" : RegName), ("r184_value" : RegName), ("r182_value" : RegName), ("r180_value" : RegName), ("r178_value" : RegName), ("r176_value" : RegName), ("r174_value" : RegName), ("r172_value" : RegName), ("r170_value" : RegName), ("r168_value" : RegName), ("r166_value" : RegName), ("r164_value" : RegName), ("r162_value" : RegName), ("r160_value" : RegName), ("r158_value" : RegName), ("r156_value" : RegName), ("r154_value" : RegName), ("r152_value" : RegName), ("r150_value" : RegName), ("r148_value" : RegName), ("r146_value" : RegName), ("r144_value" : RegName), ("r142_value" : RegName), ("r140_value" : RegName), ("r138_value" : RegName), ("r136_value" : RegName), ("r134_value" : RegName), ("r132_value" : RegName), ("r130_value" : RegName), ("r128_value" : RegName), ("r126_value" : RegName), ("r124_value" : RegName), ("r122_value" : RegName), ("r120_value" : RegName)],
   [("r118_z" : RegName), ("r122_z" : RegName), ("r120_z" : RegName)],
   [("r122_col" : RegName), ("r124_col" : RegName)],
   [("r122_group" : RegName), ("r124_group" : RegName)],
   [("r122_lane" : RegName), ("r124_lane" : RegName)],
   [("r122_left" : RegName), ("r124_left" : RegName)],
   [("r122_right" : RegName), ("r124_right" : RegName)],
   [("r122_row" : RegName), ("r124_row" : RegName)],
   [("r124_z" : RegName), ("r132_z" : RegName), ("r130_z" : RegName), ("r128_z" : RegName), ("r126_z" : RegName)],
   [("r131_lane" : RegName), ("r133_lane" : RegName)],
   [("r132_col" : RegName), ("r134_col" : RegName)],
   [("r132_group" : RegName), ("r134_group" : RegName)],
   [("r132_lane" : RegName), ("r134_lane" : RegName)],
   [("r132_left" : RegName), ("r134_left" : RegName)],
   [("r132_right" : RegName), ("r134_right" : RegName)],
   [("r132_row" : RegName), ("r134_row" : RegName)],
   [("r134_z" : RegName), ("r138_z" : RegName), ("r136_z" : RegName)],
   [("r135_col" : RegName), ("r137_col" : RegName)],
   [("r135_group" : RegName), ("r137_group" : RegName)],
   [("r135_lane" : RegName), ("r137_lane" : RegName)],
   [("r135_left" : RegName), ("r137_left" : RegName)],
   [("r135_right" : RegName), ("r137_right" : RegName)],
   [("r135_row" : RegName), ("r137_row" : RegName)],
   [("r137_z" : RegName), ("r145_z" : RegName), ("r143_z" : RegName), ("r141_z" : RegName), ("r139_z" : RegName)],
   [("r138_col" : RegName), ("r140_col" : RegName)],
   [("r138_group" : RegName), ("r140_group" : RegName)],
   [("r138_lane" : RegName), ("r140_lane" : RegName)],
   [("r138_left" : RegName), ("r140_left" : RegName)],
   [("r138_right" : RegName), ("r140_right" : RegName)],
   [("r138_row" : RegName), ("r140_row" : RegName)],
   [("r140_z" : RegName), ("r158_z" : RegName), ("r156_z" : RegName), ("r154_z" : RegName), ("r152_z" : RegName), ("r150_z" : RegName), ("r148_z" : RegName), ("r146_z" : RegName), ("r144_z" : RegName), ("r142_z" : RegName)],
   [("r145_col" : RegName), ("r147_col" : RegName)],
   [("r145_group" : RegName), ("r147_group" : RegName)],
   [("r145_lane" : RegName), ("r147_lane" : RegName)],
   [("r145_left" : RegName), ("r147_left" : RegName)],
   [("r145_right" : RegName), ("r147_right" : RegName)],
   [("r145_row" : RegName), ("r147_row" : RegName)],
   [("r147_z" : RegName), ("r155_z" : RegName), ("r153_z" : RegName), ("r151_z" : RegName), ("r149_z" : RegName)],
   [("r154_lane" : RegName), ("r156_lane" : RegName)],
   [("r155_col" : RegName), ("r157_col" : RegName)],
   [("r155_group" : RegName), ("r157_group" : RegName)],
   [("r155_lane" : RegName), ("r157_lane" : RegName)],
   [("r155_left" : RegName), ("r157_left" : RegName)],
   [("r155_right" : RegName), ("r157_right" : RegName)],
   [("r155_row" : RegName), ("r157_row" : RegName)],
   [("r157_z" : RegName), ("r161_z" : RegName), ("r159_z" : RegName)],
   [("r158_col" : RegName), ("r160_col" : RegName)],
   [("r158_group" : RegName), ("r160_group" : RegName)],
   [("r158_lane" : RegName), ("r160_lane" : RegName)],
   [("r158_left" : RegName), ("r160_left" : RegName)],
   [("r158_right" : RegName), ("r160_right" : RegName)],
   [("r158_row" : RegName), ("r160_row" : RegName)],
   [("r160_z" : RegName), ("r168_z" : RegName), ("r166_z" : RegName), ("r164_z" : RegName), ("r162_z" : RegName)],
   [("r161_col" : RegName), ("r163_col" : RegName)],
   [("r161_group" : RegName), ("r163_group" : RegName)],
   [("r161_lane" : RegName), ("r163_lane" : RegName)],
   [("r161_left" : RegName), ("r163_left" : RegName)],
   [("r161_right" : RegName), ("r163_right" : RegName)],
   [("r161_row" : RegName), ("r163_row" : RegName)],
   [("r163_z" : RegName), ("r181_z" : RegName), ("r179_z" : RegName), ("r177_z" : RegName), ("r175_z" : RegName), ("r173_z" : RegName), ("r171_z" : RegName), ("r169_z" : RegName), ("r167_z" : RegName), ("r165_z" : RegName)],
   [("r168_col" : RegName), ("r170_col" : RegName)],
   [("r168_group" : RegName), ("r170_group" : RegName)],
   [("r168_lane" : RegName), ("r170_lane" : RegName)],
   [("r168_left" : RegName), ("r170_left" : RegName)],
   [("r168_right" : RegName), ("r170_right" : RegName)],
   [("r168_row" : RegName), ("r170_row" : RegName)],
   [("r170_z" : RegName), ("r178_z" : RegName), ("r176_z" : RegName), ("r174_z" : RegName), ("r172_z" : RegName)],
   [("r177_lane" : RegName), ("r179_lane" : RegName)],
   [("r178_col" : RegName), ("r180_col" : RegName)],
   [("r178_group" : RegName), ("r180_group" : RegName)],
   [("r178_lane" : RegName), ("r180_lane" : RegName)],
   [("r178_left" : RegName), ("r180_left" : RegName)],
   [("r178_right" : RegName), ("r180_right" : RegName)],
   [("r178_row" : RegName), ("r180_row" : RegName)],
   [("r180_z" : RegName), ("r184_z" : RegName), ("r182_z" : RegName)],
   [("r181_col" : RegName), ("r183_col" : RegName)],
   [("r181_group" : RegName), ("r183_group" : RegName)],
   [("r181_lane" : RegName), ("r183_lane" : RegName)],
   [("r181_left" : RegName), ("r183_left" : RegName)],
   [("r181_right" : RegName), ("r183_right" : RegName)],
   [("r181_row" : RegName), ("r183_row" : RegName)],
   [("r183_z" : RegName), ("r189_z" : RegName), ("r187_z" : RegName), ("r185_z" : RegName)],
   [("r184_col" : RegName), ("r186_col" : RegName)],
   [("r184_group" : RegName), ("r186_group" : RegName)],
   [("r184_lane" : RegName), ("r186_lane" : RegName)],
   [("r184_left" : RegName), ("r186_left" : RegName)],
   [("r184_right" : RegName), ("r186_right" : RegName)],
   [("r184_row" : RegName), ("r186_row" : RegName)],
   [("r186_z" : RegName), ("r188_z" : RegName)],
   [("r188_col" : RegName), ("r190_col" : RegName)],
   [("r188_group" : RegName), ("r190_group" : RegName)],
   [("r188_lane" : RegName), ("r190_lane" : RegName)],
   [("r188_left" : RegName), ("r190_left" : RegName)],
   [("r188_right" : RegName), ("r190_right" : RegName)],
   [("r188_row" : RegName), ("r190_row" : RegName)],
   [("r189_col" : RegName), ("r191_col" : RegName)],
   [("r189_group" : RegName), ("r191_group" : RegName)],
   [("r189_lane" : RegName), ("r191_lane" : RegName)],
   [("r189_left" : RegName), ("r191_left" : RegName)],
   [("r189_right" : RegName), ("r191_right" : RegName)],
   [("r189_row" : RegName), ("r191_row" : RegName)],
   [("r190_z" : RegName), ("r192_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_12" : RegionName), ("candidate_vadd_13" : RegionName), ("candidate_vadd_14" : RegionName), ("candidate_vadd_15" : RegionName)],
   [("candidate_vbmm_10" : RegionName), ("candidate_vbmm_12" : RegionName), ("candidate_vbmm_14" : RegionName), ("candidate_vbmm_4" : RegionName), ("candidate_vbmm_6" : RegionName), ("candidate_vbmm_8" : RegionName)],
   [("candidate_vbmm_11" : RegionName), ("candidate_vbmm_13" : RegionName), ("candidate_vbmm_15" : RegionName), ("candidate_vbmm_17" : RegionName), ("candidate_vbmm_19" : RegionName)],
   [("candidate_vbmm_16" : RegionName), ("candidate_vbmm_18" : RegionName), ("candidate_vbmm_20" : RegionName), ("candidate_vbmm_22" : RegionName)],
   [("candidate_vbmm_21" : RegionName), ("candidate_vbmm_23" : RegionName)],
   [("candidate_vbmm_24" : RegionName), ("candidate_vbmm_26" : RegionName)],
   [("candidate_vbmm_25" : RegionName), ("candidate_vbmm_27" : RegionName)],
   [("candidate_vbmm_7" : RegionName), ("candidate_vbmm_9" : RegionName)],
   [("candidate_vcat_10" : RegionName), ("candidate_vcat_7" : RegionName), ("candidate_vcat_8" : RegionName), ("candidate_vcat_9" : RegionName)],
   [("candidate_vcat_11" : RegionName), ("candidate_vcat_12" : RegionName), ("candidate_vcat_13" : RegionName), ("candidate_vcat_14" : RegionName)],
   [("candidate_vmul_24" : RegionName), ("candidate_vmul_26" : RegionName), ("candidate_vmul_28" : RegionName), ("candidate_vmul_30" : RegionName), ("candidate_vmul_32" : RegionName)],
   [("candidate_vmul_25" : RegionName), ("candidate_vmul_27" : RegionName)],
   [("candidate_vmul_29" : RegionName), ("candidate_vmul_31" : RegionName), ("candidate_vmul_33" : RegionName), ("candidate_vmul_35" : RegionName), ("candidate_vmul_37" : RegionName)],
   [("candidate_vmul_34" : RegionName), ("candidate_vmul_36" : RegionName), ("candidate_vmul_38" : RegionName), ("candidate_vmul_40" : RegionName)],
   [("candidate_vsub_10" : RegionName), ("candidate_vsub_8" : RegionName), ("candidate_vsub_16" : RegionName), ("candidate_vsub_14" : RegionName), ("candidate_vsub_12" : RegionName)],
   [("candidate_vsub_11" : RegionName), ("candidate_vsub_9" : RegionName), ("candidate_vsub_7" : RegionName), ("candidate_vsub_17" : RegionName), ("candidate_vsub_15" : RegionName), ("candidate_vsub_13" : RegionName)],
   [("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_24" : RegionName)],
   [("candidate_vto_copy_38" : RegionName), ("candidate_vto_copy_44" : RegionName), ("candidate_vto_copy_50" : RegionName), ("candidate_vto_copy_56" : RegionName), ("candidate_vto_copy_62" : RegionName)],
   [("candidate_vto_copy_39" : RegionName), ("candidate_vto_copy_45" : RegionName), ("candidate_vto_copy_51" : RegionName)],
   [("candidate_vto_copy_40" : RegionName), ("candidate_vto_copy_46" : RegionName), ("candidate_vto_copy_52" : RegionName), ("candidate_vto_copy_58" : RegionName), ("candidate_vto_copy_64" : RegionName)],
   [("candidate_vto_copy_41" : RegionName), ("candidate_vto_copy_47" : RegionName), ("candidate_vto_copy_53" : RegionName), ("candidate_vto_copy_59" : RegionName)],
   [("candidate_vto_copy_42" : RegionName), ("candidate_vto_copy_48" : RegionName), ("candidate_vto_copy_54" : RegionName), ("candidate_vto_copy_60" : RegionName), ("candidate_vto_copy_66" : RegionName)],
   [("candidate_vto_copy_49" : RegionName), ("candidate_vto_copy_55" : RegionName), ("candidate_vto_copy_61" : RegionName), ("candidate_vto_copy_67" : RegionName)],
   [("candidate_vto_copy_57" : RegionName), ("candidate_vto_copy_63" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_12", "candidate_vadd_13", "candidate_vadd_14", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_17", "candidate_vbmm_18", "candidate_vbmm_20", "candidate_vbmm_21", "candidate_vbmm_24"]

private def ports1 : List RegionName :=
  ["candidate_vbmm_25", "candidate_vbmm_4", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8", "candidate_vcat_11", "candidate_vcat_12", "candidate_vcat_13", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp", "candidate_vexp_1", "candidate_vexp_2"]

private def ports2 : List RegionName :=
  ["candidate_vgt_3", "candidate_vgt_4", "candidate_vgt_5", "candidate_vmasked_fill_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmm_10", "candidate_vmul_24", "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30", "candidate_vmul_31"]

private def ports3 : List RegionName :=
  ["candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_35", "candidate_vmul_36", "candidate_vmul_38", "candidate_vsub_10", "candidate_vsub_11", "candidate_vsub_12", "candidate_vsub_13", "candidate_vsub_14", "candidate_vsub_15", "candidate_vsub_16", "candidate_vsub_17", "candidate_vsub_9"]

private def ports4 : List RegionName :=
  ["candidate_vsum_1", "candidate_vsum_2", "candidate_vsum_3", "candidate_vto_copy_22", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48"]

private def ports5 : List RegionName :=
  ["candidate_vto_copy_49", "candidate_vto_copy_50", "candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vto_copy_57", "candidate_vto_copy_58", "candidate_vto_copy_60", "candidate_vto_copy_61", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.CandidateSuffixSource
