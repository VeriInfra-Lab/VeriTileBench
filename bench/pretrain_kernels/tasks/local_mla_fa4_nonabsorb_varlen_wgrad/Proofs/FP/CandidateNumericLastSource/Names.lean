import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericLastSource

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
  [(("r100_value" : RegName), ("r95_value" : RegName)),
   (("r100_z" : RegName), ("r95_z" : RegName)),
   (("r86_value" : RegName), ("r96_value" : RegName)),
   (("r86_z" : RegName), ("r96_z" : RegName)),
   (("r87_value" : RegName), ("r97_value" : RegName)),
   (("r87_z" : RegName), ("r97_z" : RegName)),
   (("r88_col" : RegName), ("r93_col" : RegName)),
   (("r88_group" : RegName), ("r93_group" : RegName)),
   (("r88_lane" : RegName), ("r93_lane" : RegName)),
   (("r88_left" : RegName), ("r93_left" : RegName)),
   (("r88_right" : RegName), ("r93_right" : RegName)),
   (("r88_row" : RegName), ("r93_row" : RegName)),
   (("r88_value" : RegName), ("r98_value" : RegName)),
   (("r89_value" : RegName), ("r99_value" : RegName)),
   (("r89_z" : RegName), ("r99_z" : RegName)),
   (("r90_value" : RegName), ("r100_value" : RegName)),
   (("r90_z" : RegName), ("r100_z" : RegName)),
   (("r91_value" : RegName), ("r86_value" : RegName)),
   (("r91_z" : RegName), ("r86_z" : RegName)),
   (("r92_value" : RegName), ("r87_value" : RegName)),
   (("r92_z" : RegName), ("r87_z" : RegName)),
   (("r93_col" : RegName), ("r88_col" : RegName)),
   (("r93_group" : RegName), ("r88_group" : RegName)),
   (("r93_lane" : RegName), ("r88_lane" : RegName)),
   (("r93_left" : RegName), ("r88_left" : RegName)),
   (("r93_right" : RegName), ("r88_right" : RegName)),
   (("r93_row" : RegName), ("r88_row" : RegName)),
   (("r93_value" : RegName), ("r88_value" : RegName)),
   (("r93_z" : RegName), ("r98_z" : RegName)),
   (("r94_lane" : RegName), ("r99_lane" : RegName)),
   (("r94_maximum" : RegName), ("r99_maximum" : RegName)),
   (("r94_row_values" : RegName), ("r99_row_values" : RegName)),
   (("r94_total" : RegName), ("r99_total" : RegName)),
   (("r94_value" : RegName), ("r89_value" : RegName)),
   (("r94_weights" : RegName), ("r99_weights" : RegName)),
   (("r94_z" : RegName), ("r89_z" : RegName)),
   (("r95_value" : RegName), ("r90_value" : RegName)),
   (("r95_z" : RegName), ("r90_z" : RegName)),
   (("r96_value" : RegName), ("r91_value" : RegName)),
   (("r96_z" : RegName), ("r91_z" : RegName)),
   (("r97_value" : RegName), ("r92_value" : RegName)),
   (("r97_z" : RegName), ("r92_z" : RegName)),
   (("r98_value" : RegName), ("r93_value" : RegName)),
   (("r98_z" : RegName), ("r93_z" : RegName)),
   (("r99_lane" : RegName), ("r94_lane" : RegName)),
   (("r99_maximum" : RegName), ("r94_maximum" : RegName)),
   (("r99_row_values" : RegName), ("r94_row_values" : RegName)),
   (("r99_total" : RegName), ("r94_total" : RegName)),
   (("r99_value" : RegName), ("r94_value" : RegName)),
   (("r99_weights" : RegName), ("r94_weights" : RegName)),
   (("r99_z" : RegName), ("r94_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vadd_14" : RegionName), ("candidate_vadd_8" : RegionName)),
   (("candidate_vadd_8" : RegionName), ("candidate_vadd_14" : RegionName)),
   (("candidate_vbmm_11" : RegionName), ("candidate_vbmm_6" : RegionName)),
   (("candidate_vbmm_6" : RegionName), ("candidate_vbmm_11" : RegionName)),
   (("candidate_vcat_6" : RegionName), ("candidate_vcat_8" : RegionName)),
   (("candidate_vcat_7" : RegionName), ("candidate_vcat_6" : RegionName)),
   (("candidate_vcat_8" : RegionName), ("candidate_vcat_7" : RegionName)),
   (("candidate_vgt_2" : RegionName), ("candidate_vgt_5" : RegionName)),
   (("candidate_vgt_5" : RegionName), ("candidate_vgt_2" : RegionName)),
   (("candidate_vmasked_fill_2" : RegionName), ("candidate_vmasked_fill_5" : RegionName)),
   (("candidate_vmasked_fill_5" : RegionName), ("candidate_vmasked_fill_2" : RegionName)),
   (("candidate_vmul_23" : RegionName), ("candidate_vmul_26" : RegionName)),
   (("candidate_vmul_26" : RegionName), ("candidate_vmul_23" : RegionName)),
   (("candidate_vsoftmax_2" : RegionName), ("candidate_vsoftmax_5" : RegionName)),
   (("candidate_vsoftmax_5" : RegionName), ("candidate_vsoftmax_2" : RegionName)),
   (("candidate_vsub_11" : RegionName), ("candidate_vsub_8" : RegionName)),
   (("candidate_vsub_8" : RegionName), ("candidate_vsub_11" : RegionName)),
   (("candidate_vto_copy_29" : RegionName), ("candidate_vto_copy_43" : RegionName)),
   (("candidate_vto_copy_30" : RegionName), ("candidate_vto_copy_44" : RegionName)),
   (("candidate_vto_copy_31" : RegionName), ("candidate_vto_copy_45" : RegionName)),
   (("candidate_vto_copy_43" : RegionName), ("candidate_vto_copy_29" : RegionName)),
   (("candidate_vto_copy_44" : RegionName), ("candidate_vto_copy_30" : RegionName)),
   (("candidate_vto_copy_45" : RegionName), ("candidate_vto_copy_31" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vbmm_11", "candidate_vcat_7", "candidate_vcat_8", "candidate_vgt_5", "candidate_vmasked_fill_5", "candidate_vmul_26", "candidate_vsoftmax_5", "candidate_vsub_11", "candidate_vto_copy_43", "candidate_vto_copy_44", "candidate_vto_copy_45"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericLastSource
