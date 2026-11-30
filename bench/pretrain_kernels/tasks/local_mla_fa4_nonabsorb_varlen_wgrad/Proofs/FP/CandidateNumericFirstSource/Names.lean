import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericFirstSource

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
  [(("r66_value" : RegName), ("r76_value" : RegName)),
   (("r66_z" : RegName), ("r68_z" : RegName)),
   (("r67_value" : RegName), ("r66_value" : RegName)),
   (("r67_z" : RegName), ("r66_z" : RegName)),
   (("r68_col" : RegName), ("r69_col" : RegName)),
   (("r68_group" : RegName), ("r69_group" : RegName)),
   (("r68_lane" : RegName), ("r69_lane" : RegName)),
   (("r68_left" : RegName), ("r69_left" : RegName)),
   (("r68_right" : RegName), ("r69_right" : RegName)),
   (("r68_row" : RegName), ("r69_row" : RegName)),
   (("r68_value" : RegName), ("r67_value" : RegName)),
   (("r68_z" : RegName), ("r67_z" : RegName)),
   (("r69_col" : RegName), ("r68_col" : RegName)),
   (("r69_group" : RegName), ("r68_group" : RegName)),
   (("r69_lane" : RegName), ("r68_lane" : RegName)),
   (("r69_left" : RegName), ("r68_left" : RegName)),
   (("r69_right" : RegName), ("r68_right" : RegName)),
   (("r69_row" : RegName), ("r68_row" : RegName)),
   (("r69_value" : RegName), ("r68_value" : RegName)),
   (("r69_z" : RegName), ("r76_z" : RegName)),
   (("r70_value" : RegName), ("r69_value" : RegName)),
   (("r70_z" : RegName), ("r69_z" : RegName)),
   (("r71_value" : RegName), ("r70_value" : RegName)),
   (("r71_z" : RegName), ("r70_z" : RegName)),
   (("r72_value" : RegName), ("r71_value" : RegName)),
   (("r72_z" : RegName), ("r71_z" : RegName)),
   (("r73_value" : RegName), ("r72_value" : RegName)),
   (("r73_z" : RegName), ("r72_z" : RegName)),
   (("r74_lane" : RegName), ("r75_lane" : RegName)),
   (("r74_maximum" : RegName), ("r75_maximum" : RegName)),
   (("r74_row_values" : RegName), ("r75_row_values" : RegName)),
   (("r74_total" : RegName), ("r75_total" : RegName)),
   (("r74_value" : RegName), ("r73_value" : RegName)),
   (("r74_weights" : RegName), ("r75_weights" : RegName)),
   (("r74_z" : RegName), ("r73_z" : RegName)),
   (("r75_lane" : RegName), ("r74_lane" : RegName)),
   (("r75_maximum" : RegName), ("r74_maximum" : RegName)),
   (("r75_row_values" : RegName), ("r74_row_values" : RegName)),
   (("r75_total" : RegName), ("r74_total" : RegName)),
   (("r75_value" : RegName), ("r74_value" : RegName)),
   (("r75_weights" : RegName), ("r74_weights" : RegName)),
   (("r75_z" : RegName), ("r74_z" : RegName)),
   (("r76_value" : RegName), ("r75_value" : RegName)),
   (("r76_z" : RegName), ("r75_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vadd_12" : RegionName), ("candidate_vadd_6" : RegionName)),
   (("candidate_vadd_6" : RegionName), ("candidate_vadd_12" : RegionName)),
   (("candidate_vbmm_2" : RegionName), ("candidate_vbmm_7" : RegionName)),
   (("candidate_vbmm_7" : RegionName), ("candidate_vbmm_2" : RegionName)),
   (("candidate_vcat_6" : RegionName), ("candidate_vcat_8" : RegionName)),
   (("candidate_vcat_7" : RegionName), ("candidate_vcat_6" : RegionName)),
   (("candidate_vcat_8" : RegionName), ("candidate_vcat_7" : RegionName)),
   (("candidate_vgt" : RegionName), ("candidate_vgt_3" : RegionName)),
   (("candidate_vgt_3" : RegionName), ("candidate_vgt" : RegionName)),
   (("candidate_vmasked_fill" : RegionName), ("candidate_vmasked_fill_3" : RegionName)),
   (("candidate_vmasked_fill_3" : RegionName), ("candidate_vmasked_fill" : RegionName)),
   (("candidate_vmul_21" : RegionName), ("candidate_vmul_24" : RegionName)),
   (("candidate_vmul_24" : RegionName), ("candidate_vmul_21" : RegionName)),
   (("candidate_vsoftmax" : RegionName), ("candidate_vsoftmax_3" : RegionName)),
   (("candidate_vsoftmax_3" : RegionName), ("candidate_vsoftmax" : RegionName)),
   (("candidate_vsub_6" : RegionName), ("candidate_vsub_9" : RegionName)),
   (("candidate_vsub_9" : RegionName), ("candidate_vsub_6" : RegionName)),
   (("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_37" : RegionName)),
   (("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_38" : RegionName)),
   (("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_39" : RegionName)),
   (("candidate_vto_copy_37" : RegionName), ("candidate_vto_copy_23" : RegionName)),
   (("candidate_vto_copy_38" : RegionName), ("candidate_vto_copy_24" : RegionName)),
   (("candidate_vto_copy_39" : RegionName), ("candidate_vto_copy_25" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_12", "candidate_vbmm_7", "candidate_vcat_7", "candidate_vcat_8", "candidate_vgt_3", "candidate_vmasked_fill_3", "candidate_vmul_24", "candidate_vsoftmax_3", "candidate_vsub_9", "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericFirstSource
