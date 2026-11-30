import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardFirstSource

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
  [(("r123_col" : RegName), ("r129_col" : RegName)),
   (("r123_group" : RegName), ("r129_group" : RegName)),
   (("r123_lane" : RegName), ("r129_lane" : RegName)),
   (("r123_left" : RegName), ("r129_left" : RegName)),
   (("r123_right" : RegName), ("r129_right" : RegName)),
   (("r123_row" : RegName), ("r129_row" : RegName)),
   (("r123_value" : RegName), ("r129_value" : RegName)),
   (("r124_value" : RegName), ("r130_value" : RegName)),
   (("r124_z" : RegName), ("r130_z" : RegName)),
   (("r125_value" : RegName), ("r128_value" : RegName)),
   (("r125_z" : RegName), ("r128_z" : RegName)),
   (("r126_col" : RegName), ("r123_col" : RegName)),
   (("r126_group" : RegName), ("r123_group" : RegName)),
   (("r126_lane" : RegName), ("r123_lane" : RegName)),
   (("r126_left" : RegName), ("r123_left" : RegName)),
   (("r126_right" : RegName), ("r123_right" : RegName)),
   (("r126_row" : RegName), ("r123_row" : RegName)),
   (("r126_value" : RegName), ("r123_value" : RegName)),
   (("r127_value" : RegName), ("r124_value" : RegName)),
   (("r127_z" : RegName), ("r124_z" : RegName)),
   (("r128_value" : RegName), ("r125_value" : RegName)),
   (("r128_z" : RegName), ("r125_z" : RegName)),
   (("r129_col" : RegName), ("r126_col" : RegName)),
   (("r129_group" : RegName), ("r126_group" : RegName)),
   (("r129_lane" : RegName), ("r126_lane" : RegName)),
   (("r129_left" : RegName), ("r126_left" : RegName)),
   (("r129_right" : RegName), ("r126_right" : RegName)),
   (("r129_row" : RegName), ("r126_row" : RegName)),
   (("r129_value" : RegName), ("r126_value" : RegName)),
   (("r130_value" : RegName), ("r127_value" : RegName)),
   (("r130_z" : RegName), ("r127_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_46" : RegionName), ("candidate_vto_copy_47" : RegionName)),
   (("candidate_vto_copy_47" : RegionName), ("candidate_vto_copy_48" : RegionName)),
   (("candidate_vto_copy_48" : RegionName), ("candidate_vto_copy_49" : RegionName)),
   (("candidate_vto_copy_49" : RegionName), ("candidate_vto_copy_50" : RegionName)),
   (("candidate_vto_copy_50" : RegionName), ("candidate_vto_copy_51" : RegionName)),
   (("candidate_vto_copy_51" : RegionName), ("candidate_vto_copy_46" : RegionName)),
   (("candidate_vto_copy_52" : RegionName), ("candidate_vto_copy_53" : RegionName)),
   (("candidate_vto_copy_53" : RegionName), ("candidate_vto_copy_54" : RegionName)),
   (("candidate_vto_copy_54" : RegionName), ("candidate_vto_copy_52" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_15", "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_16", "candidate_vbmm_17", "candidate_vbmm_6", "candidate_vcat_10", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vexp", "candidate_vgt_6", "candidate_vmasked_fill_6", "candidate_vmm_10", "candidate_vmul_27", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_31", "candidate_vsub_12", "candidate_vsub_13", "candidate_vsub_14", "candidate_vsum_1", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49", "candidate_vto_copy_50", "candidate_vto_copy_52", "candidate_vto_copy_53"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardFirstSource
