import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardLastSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_reuse_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r165_value" : RegName), ("r192_value" : RegName)),
   (("r165_z" : RegName), ("r183_z" : RegName)),
   (("r166_value" : RegName), ("r193_value" : RegName)),
   (("r166_z" : RegName), ("r193_z" : RegName)),
   (("r167_value" : RegName), ("r194_value" : RegName)),
   (("r167_z" : RegName), ("r194_z" : RegName)),
   (("r168_value" : RegName), ("r195_value" : RegName)),
   (("r168_z" : RegName), ("r180_z" : RegName)),
   (("r169_value" : RegName), ("r196_value" : RegName)),
   (("r169_z" : RegName), ("r196_z" : RegName)),
   (("r170_col" : RegName), ("r176_col" : RegName)),
   (("r170_group" : RegName), ("r176_group" : RegName)),
   (("r170_lane" : RegName), ("r176_lane" : RegName)),
   (("r170_left" : RegName), ("r176_left" : RegName)),
   (("r170_right" : RegName), ("r176_right" : RegName)),
   (("r170_row" : RegName), ("r176_row" : RegName)),
   (("r170_value" : RegName), ("r188_value" : RegName)),
   (("r171_value" : RegName), ("r165_value" : RegName)),
   (("r171_z" : RegName), ("r165_z" : RegName)),
   (("r172_value" : RegName), ("r166_value" : RegName)),
   (("r172_z" : RegName), ("r166_z" : RegName)),
   (("r173_value" : RegName), ("r167_value" : RegName)),
   (("r173_z" : RegName), ("r167_z" : RegName)),
   (("r174_value" : RegName), ("r168_value" : RegName)),
   (("r174_z" : RegName), ("r168_z" : RegName)),
   (("r175_value" : RegName), ("r169_value" : RegName)),
   (("r175_z" : RegName), ("r169_z" : RegName)),
   (("r176_col" : RegName), ("r170_col" : RegName)),
   (("r176_group" : RegName), ("r170_group" : RegName)),
   (("r176_lane" : RegName), ("r170_lane" : RegName)),
   (("r176_left" : RegName), ("r170_left" : RegName)),
   (("r176_right" : RegName), ("r170_right" : RegName)),
   (("r176_row" : RegName), ("r170_row" : RegName)),
   (("r176_value" : RegName), ("r170_value" : RegName)),
   (("r176_z" : RegName), ("r188_z" : RegName)),
   (("r177_value" : RegName), ("r171_value" : RegName)),
   (("r177_z" : RegName), ("r171_z" : RegName)),
   (("r178_value" : RegName), ("r172_value" : RegName)),
   (("r178_z" : RegName), ("r172_z" : RegName)),
   (("r179_lane" : RegName), ("r185_lane" : RegName)),
   (("r179_value" : RegName), ("r173_value" : RegName)),
   (("r179_z" : RegName), ("r173_z" : RegName)),
   (("r180_col" : RegName), ("r195_col" : RegName)),
   (("r180_group" : RegName), ("r195_group" : RegName)),
   (("r180_lane" : RegName), ("r195_lane" : RegName)),
   (("r180_left" : RegName), ("r195_left" : RegName)),
   (("r180_right" : RegName), ("r195_right" : RegName)),
   (("r180_row" : RegName), ("r195_row" : RegName)),
   (("r180_value" : RegName), ("r174_value" : RegName)),
   (("r180_z" : RegName), ("r174_z" : RegName)),
   (("r181_value" : RegName), ("r175_value" : RegName)),
   (("r181_z" : RegName), ("r175_z" : RegName)),
   (("r182_value" : RegName), ("r176_value" : RegName)),
   (("r182_z" : RegName), ("r176_z" : RegName)),
   (("r183_col" : RegName), ("r192_col" : RegName)),
   (("r183_group" : RegName), ("r192_group" : RegName)),
   (("r183_lane" : RegName), ("r192_lane" : RegName)),
   (("r183_left" : RegName), ("r192_left" : RegName)),
   (("r183_right" : RegName), ("r192_right" : RegName)),
   (("r183_row" : RegName), ("r192_row" : RegName)),
   (("r183_value" : RegName), ("r177_value" : RegName)),
   (("r183_z" : RegName), ("r177_z" : RegName)),
   (("r184_value" : RegName), ("r178_value" : RegName)),
   (("r184_z" : RegName), ("r178_z" : RegName)),
   (("r185_lane" : RegName), ("r179_lane" : RegName)),
   (("r185_value" : RegName), ("r179_value" : RegName)),
   (("r185_z" : RegName), ("r179_z" : RegName)),
   (("r186_col" : RegName), ("r180_col" : RegName)),
   (("r186_group" : RegName), ("r180_group" : RegName)),
   (("r186_lane" : RegName), ("r180_lane" : RegName)),
   (("r186_left" : RegName), ("r180_left" : RegName)),
   (("r186_right" : RegName), ("r180_right" : RegName)),
   (("r186_row" : RegName), ("r180_row" : RegName)),
   (("r186_value" : RegName), ("r180_value" : RegName)),
   (("r187_value" : RegName), ("r181_value" : RegName)),
   (("r187_z" : RegName), ("r181_z" : RegName)),
   (("r188_value" : RegName), ("r182_value" : RegName)),
   (("r188_z" : RegName), ("r182_z" : RegName)),
   (("r192_col" : RegName), ("r183_col" : RegName)),
   (("r192_group" : RegName), ("r183_group" : RegName)),
   (("r192_lane" : RegName), ("r183_lane" : RegName)),
   (("r192_left" : RegName), ("r183_left" : RegName)),
   (("r192_right" : RegName), ("r183_right" : RegName)),
   (("r192_row" : RegName), ("r183_row" : RegName)),
   (("r192_value" : RegName), ("r183_value" : RegName)),
   (("r193_value" : RegName), ("r184_value" : RegName)),
   (("r193_z" : RegName), ("r184_z" : RegName)),
   (("r194_value" : RegName), ("r185_value" : RegName)),
   (("r194_z" : RegName), ("r185_z" : RegName)),
   (("r195_col" : RegName), ("r186_col" : RegName)),
   (("r195_group" : RegName), ("r186_group" : RegName)),
   (("r195_lane" : RegName), ("r186_lane" : RegName)),
   (("r195_left" : RegName), ("r186_left" : RegName)),
   (("r195_right" : RegName), ("r186_right" : RegName)),
   (("r195_row" : RegName), ("r186_row" : RegName)),
   (("r195_value" : RegName), ("r186_value" : RegName)),
   (("r196_value" : RegName), ("r187_value" : RegName)),
   (("r196_z" : RegName), ("r187_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_53" : RegionName), ("candidate_vto_copy_54" : RegionName)),
   (("candidate_vto_copy_54" : RegionName), ("candidate_vto_copy_55" : RegionName)),
   (("candidate_vto_copy_55" : RegionName), ("candidate_vto_copy_56" : RegionName)),
   (("candidate_vto_copy_56" : RegionName), ("candidate_vto_copy_57" : RegionName)),
   (("candidate_vto_copy_57" : RegionName), ("candidate_vto_copy_58" : RegionName)),
   (("candidate_vto_copy_58" : RegionName), ("candidate_vto_copy_53" : RegionName)),
   (("candidate_vto_copy_59" : RegionName), ("candidate_vto_copy_60" : RegionName)),
   (("candidate_vto_copy_60" : RegionName), ("candidate_vto_copy_61" : RegionName)),
   (("candidate_vto_copy_61" : RegionName), ("candidate_vto_copy_59" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vbmm_17", "candidate_vbmm_18", "candidate_vbmm_20", "candidate_vbmm_21", "candidate_vbmm_4", "candidate_vbmm_6", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp_2", "candidate_vgt_5", "candidate_vmasked_fill_5", "candidate_vmm_10", "candidate_vmul_34", "candidate_vmul_35", "candidate_vmul_36", "candidate_vmul_38", "candidate_vsub_15", "candidate_vsub_16", "candidate_vsub_17", "candidate_vsum_3", "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vto_copy_57", "candidate_vto_copy_59", "candidate_vto_copy_60"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardLastSource
