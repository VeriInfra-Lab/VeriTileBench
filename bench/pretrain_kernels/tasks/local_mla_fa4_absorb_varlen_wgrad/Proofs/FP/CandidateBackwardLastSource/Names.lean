import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardLastSource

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
  [(("r151_value" : RegName), ("r178_value" : RegName)),
   (("r151_z" : RegName), ("r169_z" : RegName)),
   (("r152_value" : RegName), ("r179_value" : RegName)),
   (("r152_z" : RegName), ("r179_z" : RegName)),
   (("r153_value" : RegName), ("r180_value" : RegName)),
   (("r153_z" : RegName), ("r180_z" : RegName)),
   (("r154_value" : RegName), ("r181_value" : RegName)),
   (("r154_z" : RegName), ("r166_z" : RegName)),
   (("r155_value" : RegName), ("r182_value" : RegName)),
   (("r155_z" : RegName), ("r182_z" : RegName)),
   (("r156_col" : RegName), ("r162_col" : RegName)),
   (("r156_group" : RegName), ("r162_group" : RegName)),
   (("r156_lane" : RegName), ("r162_lane" : RegName)),
   (("r156_left" : RegName), ("r162_left" : RegName)),
   (("r156_right" : RegName), ("r162_right" : RegName)),
   (("r156_row" : RegName), ("r162_row" : RegName)),
   (("r156_value" : RegName), ("r174_value" : RegName)),
   (("r157_value" : RegName), ("r151_value" : RegName)),
   (("r157_z" : RegName), ("r151_z" : RegName)),
   (("r158_value" : RegName), ("r152_value" : RegName)),
   (("r158_z" : RegName), ("r152_z" : RegName)),
   (("r159_value" : RegName), ("r153_value" : RegName)),
   (("r159_z" : RegName), ("r153_z" : RegName)),
   (("r160_value" : RegName), ("r154_value" : RegName)),
   (("r160_z" : RegName), ("r154_z" : RegName)),
   (("r161_value" : RegName), ("r155_value" : RegName)),
   (("r161_z" : RegName), ("r155_z" : RegName)),
   (("r162_col" : RegName), ("r156_col" : RegName)),
   (("r162_group" : RegName), ("r156_group" : RegName)),
   (("r162_lane" : RegName), ("r156_lane" : RegName)),
   (("r162_left" : RegName), ("r156_left" : RegName)),
   (("r162_right" : RegName), ("r156_right" : RegName)),
   (("r162_row" : RegName), ("r156_row" : RegName)),
   (("r162_value" : RegName), ("r156_value" : RegName)),
   (("r162_z" : RegName), ("r174_z" : RegName)),
   (("r163_value" : RegName), ("r157_value" : RegName)),
   (("r163_z" : RegName), ("r157_z" : RegName)),
   (("r164_value" : RegName), ("r158_value" : RegName)),
   (("r164_z" : RegName), ("r158_z" : RegName)),
   (("r165_lane" : RegName), ("r171_lane" : RegName)),
   (("r165_value" : RegName), ("r159_value" : RegName)),
   (("r165_z" : RegName), ("r159_z" : RegName)),
   (("r166_col" : RegName), ("r181_col" : RegName)),
   (("r166_group" : RegName), ("r181_group" : RegName)),
   (("r166_lane" : RegName), ("r181_lane" : RegName)),
   (("r166_left" : RegName), ("r181_left" : RegName)),
   (("r166_right" : RegName), ("r181_right" : RegName)),
   (("r166_row" : RegName), ("r181_row" : RegName)),
   (("r166_value" : RegName), ("r160_value" : RegName)),
   (("r166_z" : RegName), ("r160_z" : RegName)),
   (("r167_value" : RegName), ("r161_value" : RegName)),
   (("r167_z" : RegName), ("r161_z" : RegName)),
   (("r168_value" : RegName), ("r162_value" : RegName)),
   (("r168_z" : RegName), ("r162_z" : RegName)),
   (("r169_col" : RegName), ("r178_col" : RegName)),
   (("r169_group" : RegName), ("r178_group" : RegName)),
   (("r169_lane" : RegName), ("r178_lane" : RegName)),
   (("r169_left" : RegName), ("r178_left" : RegName)),
   (("r169_right" : RegName), ("r178_right" : RegName)),
   (("r169_row" : RegName), ("r178_row" : RegName)),
   (("r169_value" : RegName), ("r163_value" : RegName)),
   (("r169_z" : RegName), ("r163_z" : RegName)),
   (("r170_value" : RegName), ("r164_value" : RegName)),
   (("r170_z" : RegName), ("r164_z" : RegName)),
   (("r171_lane" : RegName), ("r165_lane" : RegName)),
   (("r171_value" : RegName), ("r165_value" : RegName)),
   (("r171_z" : RegName), ("r165_z" : RegName)),
   (("r172_col" : RegName), ("r166_col" : RegName)),
   (("r172_group" : RegName), ("r166_group" : RegName)),
   (("r172_lane" : RegName), ("r166_lane" : RegName)),
   (("r172_left" : RegName), ("r166_left" : RegName)),
   (("r172_right" : RegName), ("r166_right" : RegName)),
   (("r172_row" : RegName), ("r166_row" : RegName)),
   (("r172_value" : RegName), ("r166_value" : RegName)),
   (("r173_value" : RegName), ("r167_value" : RegName)),
   (("r173_z" : RegName), ("r167_z" : RegName)),
   (("r174_value" : RegName), ("r168_value" : RegName)),
   (("r174_z" : RegName), ("r168_z" : RegName)),
   (("r178_col" : RegName), ("r169_col" : RegName)),
   (("r178_group" : RegName), ("r169_group" : RegName)),
   (("r178_lane" : RegName), ("r169_lane" : RegName)),
   (("r178_left" : RegName), ("r169_left" : RegName)),
   (("r178_right" : RegName), ("r169_right" : RegName)),
   (("r178_row" : RegName), ("r169_row" : RegName)),
   (("r178_value" : RegName), ("r169_value" : RegName)),
   (("r179_value" : RegName), ("r170_value" : RegName)),
   (("r179_z" : RegName), ("r170_z" : RegName)),
   (("r180_value" : RegName), ("r171_value" : RegName)),
   (("r180_z" : RegName), ("r171_z" : RegName)),
   (("r181_col" : RegName), ("r172_col" : RegName)),
   (("r181_group" : RegName), ("r172_group" : RegName)),
   (("r181_lane" : RegName), ("r172_lane" : RegName)),
   (("r181_left" : RegName), ("r172_left" : RegName)),
   (("r181_right" : RegName), ("r172_right" : RegName)),
   (("r181_row" : RegName), ("r172_row" : RegName)),
   (("r181_value" : RegName), ("r172_value" : RegName)),
   (("r182_value" : RegName), ("r173_value" : RegName)),
   (("r182_z" : RegName), ("r173_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_62" : RegionName), ("candidate_vto_copy_63" : RegionName)),
   (("candidate_vto_copy_63" : RegionName), ("candidate_vto_copy_64" : RegionName)),
   (("candidate_vto_copy_64" : RegionName), ("candidate_vto_copy_65" : RegionName)),
   (("candidate_vto_copy_65" : RegionName), ("candidate_vto_copy_66" : RegionName)),
   (("candidate_vto_copy_66" : RegionName), ("candidate_vto_copy_67" : RegionName)),
   (("candidate_vto_copy_67" : RegionName), ("candidate_vto_copy_62" : RegionName)),
   (("candidate_vto_copy_68" : RegionName), ("candidate_vto_copy_69" : RegionName)),
   (("candidate_vto_copy_69" : RegionName), ("candidate_vto_copy_70" : RegionName)),
   (("candidate_vto_copy_70" : RegionName), ("candidate_vto_copy_68" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_17", "candidate_vbmm_23", "candidate_vbmm_24", "candidate_vbmm_26", "candidate_vbmm_27", "candidate_vbmm_6", "candidate_vcat_10", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp_2", "candidate_vgt_8", "candidate_vmasked_fill_8", "candidate_vmm_10", "candidate_vmul_37", "candidate_vmul_38", "candidate_vmul_39", "candidate_vmul_41", "candidate_vsub_18", "candidate_vsub_19", "candidate_vsub_20", "candidate_vsum_3", "candidate_vto_copy_62", "candidate_vto_copy_63", "candidate_vto_copy_64", "candidate_vto_copy_65", "candidate_vto_copy_66", "candidate_vto_copy_68", "candidate_vto_copy_69"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardLastSource
