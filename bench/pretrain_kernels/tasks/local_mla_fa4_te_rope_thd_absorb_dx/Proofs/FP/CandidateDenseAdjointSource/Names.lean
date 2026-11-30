import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateDenseAdjointSource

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
  [(("r184_lane" : RegName), ("r188_lane" : RegName)),
   (("r184_value" : RegName), ("r188_value" : RegName)),
   (("r184_z" : RegName), ("r186_z" : RegName)),
   (("r185_col" : RegName), ("r187_col" : RegName)),
   (("r185_group" : RegName), ("r187_group" : RegName)),
   (("r185_lane" : RegName), ("r187_lane" : RegName)),
   (("r185_left" : RegName), ("r187_left" : RegName)),
   (("r185_right" : RegName), ("r187_right" : RegName)),
   (("r185_row" : RegName), ("r187_row" : RegName)),
   (("r185_value" : RegName), ("r189_value" : RegName)),
   (("r186_col" : RegName), ("r188_col" : RegName)),
   (("r186_group" : RegName), ("r188_group" : RegName)),
   (("r186_lane" : RegName), ("r184_lane" : RegName)),
   (("r186_left" : RegName), ("r188_left" : RegName)),
   (("r186_right" : RegName), ("r188_right" : RegName)),
   (("r186_row" : RegName), ("r188_row" : RegName)),
   (("r186_value" : RegName), ("r184_value" : RegName)),
   (("r186_z" : RegName), ("r184_z" : RegName)),
   (("r187_col" : RegName), ("r185_col" : RegName)),
   (("r187_group" : RegName), ("r185_group" : RegName)),
   (("r187_lane" : RegName), ("r185_lane" : RegName)),
   (("r187_left" : RegName), ("r185_left" : RegName)),
   (("r187_right" : RegName), ("r185_right" : RegName)),
   (("r187_row" : RegName), ("r185_row" : RegName)),
   (("r187_value" : RegName), ("r185_value" : RegName)),
   (("r187_z" : RegName), ("r189_z" : RegName)),
   (("r188_col" : RegName), ("r186_col" : RegName)),
   (("r188_group" : RegName), ("r186_group" : RegName)),
   (("r188_lane" : RegName), ("r186_lane" : RegName)),
   (("r188_left" : RegName), ("r186_left" : RegName)),
   (("r188_right" : RegName), ("r186_right" : RegName)),
   (("r188_row" : RegName), ("r186_row" : RegName)),
   (("r188_value" : RegName), ("r186_value" : RegName)),
   (("r189_value" : RegName), ("r187_value" : RegName)),
   (("r189_z" : RegName), ("r187_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vadd_18" : RegionName), ("candidate_vadd_19" : RegionName)),
   (("candidate_vadd_19" : RegionName), ("candidate_vadd_18" : RegionName)),
   (("candidate_vbmm_28" : RegionName), ("candidate_vbmm_30" : RegionName)),
   (("candidate_vbmm_29" : RegionName), ("candidate_vbmm_31" : RegionName)),
   (("candidate_vbmm_30" : RegionName), ("candidate_vbmm_28" : RegionName)),
   (("candidate_vbmm_31" : RegionName), ("candidate_vbmm_29" : RegionName)),
   (("candidate_vcat_12" : RegionName), ("candidate_vcat_13" : RegionName)),
   (("candidate_vcat_13" : RegionName), ("candidate_vcat_14" : RegionName)),
   (("candidate_vcat_14" : RegionName), ("candidate_vcat_12" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_18", "candidate_vbmm_28", "candidate_vbmm_29", "candidate_vcat_12", "candidate_vcat_13", "candidate_vsum_4", "candidate_vto_copy_5"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateDenseAdjointSource
