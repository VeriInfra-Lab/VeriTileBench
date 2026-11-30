import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardFirstSource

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
  [(("r137_col" : RegName), ("r143_col" : RegName)),
   (("r137_group" : RegName), ("r143_group" : RegName)),
   (("r137_lane" : RegName), ("r143_lane" : RegName)),
   (("r137_left" : RegName), ("r143_left" : RegName)),
   (("r137_right" : RegName), ("r143_right" : RegName)),
   (("r137_row" : RegName), ("r143_row" : RegName)),
   (("r137_value" : RegName), ("r143_value" : RegName)),
   (("r138_value" : RegName), ("r144_value" : RegName)),
   (("r138_z" : RegName), ("r144_z" : RegName)),
   (("r139_value" : RegName), ("r142_value" : RegName)),
   (("r139_z" : RegName), ("r142_z" : RegName)),
   (("r140_col" : RegName), ("r137_col" : RegName)),
   (("r140_group" : RegName), ("r137_group" : RegName)),
   (("r140_lane" : RegName), ("r137_lane" : RegName)),
   (("r140_left" : RegName), ("r137_left" : RegName)),
   (("r140_right" : RegName), ("r137_right" : RegName)),
   (("r140_row" : RegName), ("r137_row" : RegName)),
   (("r140_value" : RegName), ("r137_value" : RegName)),
   (("r141_value" : RegName), ("r138_value" : RegName)),
   (("r141_z" : RegName), ("r138_z" : RegName)),
   (("r142_value" : RegName), ("r139_value" : RegName)),
   (("r142_z" : RegName), ("r139_z" : RegName)),
   (("r143_col" : RegName), ("r140_col" : RegName)),
   (("r143_group" : RegName), ("r140_group" : RegName)),
   (("r143_lane" : RegName), ("r140_lane" : RegName)),
   (("r143_left" : RegName), ("r140_left" : RegName)),
   (("r143_right" : RegName), ("r140_right" : RegName)),
   (("r143_row" : RegName), ("r140_row" : RegName)),
   (("r143_value" : RegName), ("r140_value" : RegName)),
   (("r144_value" : RegName), ("r141_value" : RegName)),
   (("r144_z" : RegName), ("r141_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_37" : RegionName), ("candidate_vto_copy_38" : RegionName)),
   (("candidate_vto_copy_38" : RegionName), ("candidate_vto_copy_39" : RegionName)),
   (("candidate_vto_copy_39" : RegionName), ("candidate_vto_copy_40" : RegionName)),
   (("candidate_vto_copy_40" : RegionName), ("candidate_vto_copy_41" : RegionName)),
   (("candidate_vto_copy_41" : RegionName), ("candidate_vto_copy_42" : RegionName)),
   (("candidate_vto_copy_42" : RegionName), ("candidate_vto_copy_37" : RegionName)),
   (("candidate_vto_copy_43" : RegionName), ("candidate_vto_copy_44" : RegionName)),
   (("candidate_vto_copy_44" : RegionName), ("candidate_vto_copy_45" : RegionName)),
   (("candidate_vto_copy_45" : RegionName), ("candidate_vto_copy_43" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_12", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_4", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp", "candidate_vgt_3", "candidate_vmasked_fill_3", "candidate_vmm_10", "candidate_vmul_24", "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_28", "candidate_vsub_10", "candidate_vsub_11", "candidate_vsub_9", "candidate_vsum_1", "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_43", "candidate_vto_copy_44"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardFirstSource
