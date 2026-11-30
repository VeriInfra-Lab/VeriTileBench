import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericMiddleSource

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
  [(("r76_value" : RegName), ("r88_value" : RegName)),
   (("r76_z" : RegName), ("r88_z" : RegName)),
   (("r77_value" : RegName), ("r86_value" : RegName)),
   (("r77_z" : RegName), ("r86_z" : RegName)),
   (("r78_col" : RegName), ("r81_col" : RegName)),
   (("r78_group" : RegName), ("r81_group" : RegName)),
   (("r78_lane" : RegName), ("r81_lane" : RegName)),
   (("r78_left" : RegName), ("r81_left" : RegName)),
   (("r78_right" : RegName), ("r81_right" : RegName)),
   (("r78_row" : RegName), ("r81_row" : RegName)),
   (("r78_value" : RegName), ("r87_value" : RegName)),
   (("r79_value" : RegName), ("r76_value" : RegName)),
   (("r79_z" : RegName), ("r76_z" : RegName)),
   (("r80_value" : RegName), ("r77_value" : RegName)),
   (("r80_z" : RegName), ("r77_z" : RegName)),
   (("r81_col" : RegName), ("r78_col" : RegName)),
   (("r81_group" : RegName), ("r78_group" : RegName)),
   (("r81_lane" : RegName), ("r78_lane" : RegName)),
   (("r81_left" : RegName), ("r78_left" : RegName)),
   (("r81_right" : RegName), ("r78_right" : RegName)),
   (("r81_row" : RegName), ("r78_row" : RegName)),
   (("r81_value" : RegName), ("r78_value" : RegName)),
   (("r81_z" : RegName), ("r87_z" : RegName)),
   (("r82_value" : RegName), ("r79_value" : RegName)),
   (("r82_z" : RegName), ("r79_z" : RegName)),
   (("r83_value" : RegName), ("r80_value" : RegName)),
   (("r83_z" : RegName), ("r80_z" : RegName)),
   (("r84_lane" : RegName), ("r87_lane" : RegName)),
   (("r84_maximum" : RegName), ("r87_maximum" : RegName)),
   (("r84_row_values" : RegName), ("r87_row_values" : RegName)),
   (("r84_total" : RegName), ("r87_total" : RegName)),
   (("r84_value" : RegName), ("r81_value" : RegName)),
   (("r84_weights" : RegName), ("r87_weights" : RegName)),
   (("r84_z" : RegName), ("r81_z" : RegName)),
   (("r85_value" : RegName), ("r82_value" : RegName)),
   (("r85_z" : RegName), ("r82_z" : RegName)),
   (("r86_value" : RegName), ("r83_value" : RegName)),
   (("r86_z" : RegName), ("r83_z" : RegName)),
   (("r87_lane" : RegName), ("r84_lane" : RegName)),
   (("r87_maximum" : RegName), ("r84_maximum" : RegName)),
   (("r87_row_values" : RegName), ("r84_row_values" : RegName)),
   (("r87_total" : RegName), ("r84_total" : RegName)),
   (("r87_value" : RegName), ("r84_value" : RegName)),
   (("r87_weights" : RegName), ("r84_weights" : RegName)),
   (("r87_z" : RegName), ("r84_z" : RegName)),
   (("r88_value" : RegName), ("r85_value" : RegName)),
   (("r88_z" : RegName), ("r85_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vadd_13" : RegionName), ("candidate_vadd_7" : RegionName)),
   (("candidate_vadd_7" : RegionName), ("candidate_vadd_13" : RegionName)),
   (("candidate_vbmm_4" : RegionName), ("candidate_vbmm_9" : RegionName)),
   (("candidate_vbmm_9" : RegionName), ("candidate_vbmm_4" : RegionName)),
   (("candidate_vcat_6" : RegionName), ("candidate_vcat_8" : RegionName)),
   (("candidate_vcat_7" : RegionName), ("candidate_vcat_6" : RegionName)),
   (("candidate_vcat_8" : RegionName), ("candidate_vcat_7" : RegionName)),
   (("candidate_vgt_1" : RegionName), ("candidate_vgt_4" : RegionName)),
   (("candidate_vgt_4" : RegionName), ("candidate_vgt_1" : RegionName)),
   (("candidate_vmasked_fill_1" : RegionName), ("candidate_vmasked_fill_4" : RegionName)),
   (("candidate_vmasked_fill_4" : RegionName), ("candidate_vmasked_fill_1" : RegionName)),
   (("candidate_vmul_22" : RegionName), ("candidate_vmul_25" : RegionName)),
   (("candidate_vmul_25" : RegionName), ("candidate_vmul_22" : RegionName)),
   (("candidate_vsoftmax_1" : RegionName), ("candidate_vsoftmax_4" : RegionName)),
   (("candidate_vsoftmax_4" : RegionName), ("candidate_vsoftmax_1" : RegionName)),
   (("candidate_vsub_10" : RegionName), ("candidate_vsub_7" : RegionName)),
   (("candidate_vsub_7" : RegionName), ("candidate_vsub_10" : RegionName)),
   (("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_40" : RegionName)),
   (("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_41" : RegionName)),
   (("candidate_vto_copy_28" : RegionName), ("candidate_vto_copy_42" : RegionName)),
   (("candidate_vto_copy_40" : RegionName), ("candidate_vto_copy_26" : RegionName)),
   (("candidate_vto_copy_41" : RegionName), ("candidate_vto_copy_27" : RegionName)),
   (("candidate_vto_copy_42" : RegionName), ("candidate_vto_copy_28" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_13", "candidate_vbmm_9", "candidate_vcat_7", "candidate_vcat_8", "candidate_vgt_4", "candidate_vmasked_fill_4", "candidate_vmul_25", "candidate_vsoftmax_4", "candidate_vsub_10", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericMiddleSource
