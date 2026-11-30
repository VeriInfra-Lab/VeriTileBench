import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardMiddleSource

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
  [(("r142_value" : RegName), ("r166_value" : RegName)),
   (("r142_z" : RegName), ("r157_z" : RegName)),
   (("r143_value" : RegName), ("r167_value" : RegName)),
   (("r143_z" : RegName), ("r167_z" : RegName)),
   (("r144_value" : RegName), ("r168_value" : RegName)),
   (("r144_z" : RegName), ("r147_z" : RegName)),
   (("r145_value" : RegName), ("r142_value" : RegName)),
   (("r145_z" : RegName), ("r142_z" : RegName)),
   (("r146_value" : RegName), ("r143_value" : RegName)),
   (("r146_z" : RegName), ("r143_z" : RegName)),
   (("r147_col" : RegName), ("r150_col" : RegName)),
   (("r147_group" : RegName), ("r150_group" : RegName)),
   (("r147_lane" : RegName), ("r150_lane" : RegName)),
   (("r147_left" : RegName), ("r150_left" : RegName)),
   (("r147_right" : RegName), ("r150_right" : RegName)),
   (("r147_row" : RegName), ("r150_row" : RegName)),
   (("r147_value" : RegName), ("r144_value" : RegName)),
   (("r147_z" : RegName), ("r144_z" : RegName)),
   (("r148_value" : RegName), ("r145_value" : RegName)),
   (("r148_z" : RegName), ("r145_z" : RegName)),
   (("r149_value" : RegName), ("r146_value" : RegName)),
   (("r149_z" : RegName), ("r146_z" : RegName)),
   (("r150_col" : RegName), ("r147_col" : RegName)),
   (("r150_group" : RegName), ("r147_group" : RegName)),
   (("r150_lane" : RegName), ("r147_lane" : RegName)),
   (("r150_left" : RegName), ("r147_left" : RegName)),
   (("r150_right" : RegName), ("r147_right" : RegName)),
   (("r150_row" : RegName), ("r147_row" : RegName)),
   (("r150_value" : RegName), ("r147_value" : RegName)),
   (("r150_z" : RegName), ("r168_z" : RegName)),
   (("r151_value" : RegName), ("r148_value" : RegName)),
   (("r151_z" : RegName), ("r148_z" : RegName)),
   (("r152_value" : RegName), ("r149_value" : RegName)),
   (("r152_z" : RegName), ("r149_z" : RegName)),
   (("r153_value" : RegName), ("r150_value" : RegName)),
   (("r153_z" : RegName), ("r150_z" : RegName)),
   (("r154_value" : RegName), ("r151_value" : RegName)),
   (("r154_z" : RegName), ("r151_z" : RegName)),
   (("r155_value" : RegName), ("r152_value" : RegName)),
   (("r155_z" : RegName), ("r152_z" : RegName)),
   (("r156_lane" : RegName), ("r159_lane" : RegName)),
   (("r156_value" : RegName), ("r153_value" : RegName)),
   (("r156_z" : RegName), ("r153_z" : RegName)),
   (("r157_col" : RegName), ("r166_col" : RegName)),
   (("r157_group" : RegName), ("r166_group" : RegName)),
   (("r157_lane" : RegName), ("r166_lane" : RegName)),
   (("r157_left" : RegName), ("r166_left" : RegName)),
   (("r157_right" : RegName), ("r166_right" : RegName)),
   (("r157_row" : RegName), ("r166_row" : RegName)),
   (("r157_value" : RegName), ("r154_value" : RegName)),
   (("r157_z" : RegName), ("r154_z" : RegName)),
   (("r158_value" : RegName), ("r155_value" : RegName)),
   (("r158_z" : RegName), ("r155_z" : RegName)),
   (("r159_lane" : RegName), ("r156_lane" : RegName)),
   (("r159_value" : RegName), ("r156_value" : RegName)),
   (("r159_z" : RegName), ("r156_z" : RegName)),
   (("r160_col" : RegName), ("r157_col" : RegName)),
   (("r160_group" : RegName), ("r157_group" : RegName)),
   (("r160_lane" : RegName), ("r157_lane" : RegName)),
   (("r160_left" : RegName), ("r157_left" : RegName)),
   (("r160_right" : RegName), ("r157_right" : RegName)),
   (("r160_row" : RegName), ("r157_row" : RegName)),
   (("r160_value" : RegName), ("r157_value" : RegName)),
   (("r161_value" : RegName), ("r158_value" : RegName)),
   (("r161_z" : RegName), ("r158_z" : RegName)),
   (("r162_value" : RegName), ("r159_value" : RegName)),
   (("r162_z" : RegName), ("r159_z" : RegName)),
   (("r163_col" : RegName), ("r169_col" : RegName)),
   (("r163_group" : RegName), ("r169_group" : RegName)),
   (("r163_lane" : RegName), ("r169_lane" : RegName)),
   (("r163_left" : RegName), ("r169_left" : RegName)),
   (("r163_right" : RegName), ("r169_right" : RegName)),
   (("r163_row" : RegName), ("r169_row" : RegName)),
   (("r163_value" : RegName), ("r169_value" : RegName)),
   (("r164_value" : RegName), ("r170_value" : RegName)),
   (("r164_z" : RegName), ("r170_z" : RegName)),
   (("r166_col" : RegName), ("r160_col" : RegName)),
   (("r166_group" : RegName), ("r160_group" : RegName)),
   (("r166_lane" : RegName), ("r160_lane" : RegName)),
   (("r166_left" : RegName), ("r160_left" : RegName)),
   (("r166_right" : RegName), ("r160_right" : RegName)),
   (("r166_row" : RegName), ("r160_row" : RegName)),
   (("r166_value" : RegName), ("r160_value" : RegName)),
   (("r167_value" : RegName), ("r161_value" : RegName)),
   (("r167_z" : RegName), ("r161_z" : RegName)),
   (("r168_value" : RegName), ("r162_value" : RegName)),
   (("r168_z" : RegName), ("r162_z" : RegName)),
   (("r169_col" : RegName), ("r163_col" : RegName)),
   (("r169_group" : RegName), ("r163_group" : RegName)),
   (("r169_lane" : RegName), ("r163_lane" : RegName)),
   (("r169_left" : RegName), ("r163_left" : RegName)),
   (("r169_right" : RegName), ("r163_right" : RegName)),
   (("r169_row" : RegName), ("r163_row" : RegName)),
   (("r169_value" : RegName), ("r163_value" : RegName)),
   (("r170_value" : RegName), ("r164_value" : RegName)),
   (("r170_z" : RegName), ("r164_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_45" : RegionName), ("candidate_vto_copy_46" : RegionName)),
   (("candidate_vto_copy_46" : RegionName), ("candidate_vto_copy_47" : RegionName)),
   (("candidate_vto_copy_47" : RegionName), ("candidate_vto_copy_48" : RegionName)),
   (("candidate_vto_copy_48" : RegionName), ("candidate_vto_copy_49" : RegionName)),
   (("candidate_vto_copy_49" : RegionName), ("candidate_vto_copy_50" : RegionName)),
   (("candidate_vto_copy_50" : RegionName), ("candidate_vto_copy_45" : RegionName)),
   (("candidate_vto_copy_51" : RegionName), ("candidate_vto_copy_52" : RegionName)),
   (("candidate_vto_copy_52" : RegionName), ("candidate_vto_copy_53" : RegionName)),
   (("candidate_vto_copy_53" : RegionName), ("candidate_vto_copy_51" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_13", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_4", "candidate_vbmm_6", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp_1", "candidate_vgt_4", "candidate_vmasked_fill_4", "candidate_vmm_10", "candidate_vmul_29", "candidate_vmul_30", "candidate_vmul_31", "candidate_vmul_33", "candidate_vsub_12", "candidate_vsub_13", "candidate_vsub_14", "candidate_vsum_2", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49", "candidate_vto_copy_51", "candidate_vto_copy_52"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardMiddleSource
