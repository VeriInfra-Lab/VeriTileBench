import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardMiddleSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r128_value" : RegName), ("r152_value" : RegName)),
   (("r128_z" : RegName), ("r143_z" : RegName)),
   (("r129_value" : RegName), ("r153_value" : RegName)),
   (("r129_z" : RegName), ("r153_z" : RegName)),
   (("r130_value" : RegName), ("r154_value" : RegName)),
   (("r130_z" : RegName), ("r133_z" : RegName)),
   (("r131_value" : RegName), ("r128_value" : RegName)),
   (("r131_z" : RegName), ("r128_z" : RegName)),
   (("r132_value" : RegName), ("r129_value" : RegName)),
   (("r132_z" : RegName), ("r129_z" : RegName)),
   (("r133_col" : RegName), ("r136_col" : RegName)),
   (("r133_group" : RegName), ("r136_group" : RegName)),
   (("r133_lane" : RegName), ("r136_lane" : RegName)),
   (("r133_left" : RegName), ("r136_left" : RegName)),
   (("r133_right" : RegName), ("r136_right" : RegName)),
   (("r133_row" : RegName), ("r136_row" : RegName)),
   (("r133_value" : RegName), ("r130_value" : RegName)),
   (("r133_z" : RegName), ("r130_z" : RegName)),
   (("r134_value" : RegName), ("r131_value" : RegName)),
   (("r134_z" : RegName), ("r131_z" : RegName)),
   (("r135_value" : RegName), ("r132_value" : RegName)),
   (("r135_z" : RegName), ("r132_z" : RegName)),
   (("r136_col" : RegName), ("r133_col" : RegName)),
   (("r136_group" : RegName), ("r133_group" : RegName)),
   (("r136_lane" : RegName), ("r133_lane" : RegName)),
   (("r136_left" : RegName), ("r133_left" : RegName)),
   (("r136_right" : RegName), ("r133_right" : RegName)),
   (("r136_row" : RegName), ("r133_row" : RegName)),
   (("r136_value" : RegName), ("r133_value" : RegName)),
   (("r136_z" : RegName), ("r154_z" : RegName)),
   (("r137_value" : RegName), ("r134_value" : RegName)),
   (("r137_z" : RegName), ("r134_z" : RegName)),
   (("r138_value" : RegName), ("r135_value" : RegName)),
   (("r138_z" : RegName), ("r135_z" : RegName)),
   (("r139_value" : RegName), ("r136_value" : RegName)),
   (("r139_z" : RegName), ("r136_z" : RegName)),
   (("r140_value" : RegName), ("r137_value" : RegName)),
   (("r140_z" : RegName), ("r137_z" : RegName)),
   (("r141_value" : RegName), ("r138_value" : RegName)),
   (("r141_z" : RegName), ("r138_z" : RegName)),
   (("r142_lane" : RegName), ("r145_lane" : RegName)),
   (("r142_value" : RegName), ("r139_value" : RegName)),
   (("r142_z" : RegName), ("r139_z" : RegName)),
   (("r143_col" : RegName), ("r152_col" : RegName)),
   (("r143_group" : RegName), ("r152_group" : RegName)),
   (("r143_lane" : RegName), ("r152_lane" : RegName)),
   (("r143_left" : RegName), ("r152_left" : RegName)),
   (("r143_right" : RegName), ("r152_right" : RegName)),
   (("r143_row" : RegName), ("r152_row" : RegName)),
   (("r143_value" : RegName), ("r140_value" : RegName)),
   (("r143_z" : RegName), ("r140_z" : RegName)),
   (("r144_value" : RegName), ("r141_value" : RegName)),
   (("r144_z" : RegName), ("r141_z" : RegName)),
   (("r145_lane" : RegName), ("r142_lane" : RegName)),
   (("r145_value" : RegName), ("r142_value" : RegName)),
   (("r145_z" : RegName), ("r142_z" : RegName)),
   (("r146_col" : RegName), ("r143_col" : RegName)),
   (("r146_group" : RegName), ("r143_group" : RegName)),
   (("r146_lane" : RegName), ("r143_lane" : RegName)),
   (("r146_left" : RegName), ("r143_left" : RegName)),
   (("r146_right" : RegName), ("r143_right" : RegName)),
   (("r146_row" : RegName), ("r143_row" : RegName)),
   (("r146_value" : RegName), ("r143_value" : RegName)),
   (("r147_value" : RegName), ("r144_value" : RegName)),
   (("r147_z" : RegName), ("r144_z" : RegName)),
   (("r148_value" : RegName), ("r145_value" : RegName)),
   (("r148_z" : RegName), ("r145_z" : RegName)),
   (("r149_col" : RegName), ("r155_col" : RegName)),
   (("r149_group" : RegName), ("r155_group" : RegName)),
   (("r149_lane" : RegName), ("r155_lane" : RegName)),
   (("r149_left" : RegName), ("r155_left" : RegName)),
   (("r149_right" : RegName), ("r155_right" : RegName)),
   (("r149_row" : RegName), ("r155_row" : RegName)),
   (("r149_value" : RegName), ("r155_value" : RegName)),
   (("r150_value" : RegName), ("r156_value" : RegName)),
   (("r150_z" : RegName), ("r156_z" : RegName)),
   (("r152_col" : RegName), ("r146_col" : RegName)),
   (("r152_group" : RegName), ("r146_group" : RegName)),
   (("r152_lane" : RegName), ("r146_lane" : RegName)),
   (("r152_left" : RegName), ("r146_left" : RegName)),
   (("r152_right" : RegName), ("r146_right" : RegName)),
   (("r152_row" : RegName), ("r146_row" : RegName)),
   (("r152_value" : RegName), ("r146_value" : RegName)),
   (("r153_value" : RegName), ("r147_value" : RegName)),
   (("r153_z" : RegName), ("r147_z" : RegName)),
   (("r154_value" : RegName), ("r148_value" : RegName)),
   (("r154_z" : RegName), ("r148_z" : RegName)),
   (("r155_col" : RegName), ("r149_col" : RegName)),
   (("r155_group" : RegName), ("r149_group" : RegName)),
   (("r155_lane" : RegName), ("r149_lane" : RegName)),
   (("r155_left" : RegName), ("r149_left" : RegName)),
   (("r155_right" : RegName), ("r149_right" : RegName)),
   (("r155_row" : RegName), ("r149_row" : RegName)),
   (("r155_value" : RegName), ("r149_value" : RegName)),
   (("r156_value" : RegName), ("r150_value" : RegName)),
   (("r156_z" : RegName), ("r150_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_54" : RegionName), ("candidate_vto_copy_55" : RegionName)),
   (("candidate_vto_copy_55" : RegionName), ("candidate_vto_copy_56" : RegionName)),
   (("candidate_vto_copy_56" : RegionName), ("candidate_vto_copy_57" : RegionName)),
   (("candidate_vto_copy_57" : RegionName), ("candidate_vto_copy_58" : RegionName)),
   (("candidate_vto_copy_58" : RegionName), ("candidate_vto_copy_59" : RegionName)),
   (("candidate_vto_copy_59" : RegionName), ("candidate_vto_copy_54" : RegionName)),
   (("candidate_vto_copy_60" : RegionName), ("candidate_vto_copy_61" : RegionName)),
   (("candidate_vto_copy_61" : RegionName), ("candidate_vto_copy_62" : RegionName)),
   (("candidate_vto_copy_62" : RegionName), ("candidate_vto_copy_60" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_16", "candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_21", "candidate_vbmm_22", "candidate_vbmm_6", "candidate_vcat_10", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp_1", "candidate_vgt_7", "candidate_vmasked_fill_7", "candidate_vmm_10", "candidate_vmul_32", "candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_36", "candidate_vsub_15", "candidate_vsub_16", "candidate_vsub_17", "candidate_vsum_2", "candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vto_copy_57", "candidate_vto_copy_58", "candidate_vto_copy_60", "candidate_vto_copy_61"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardMiddleSource
