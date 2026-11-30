import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadProductSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r60_col" : RegName), ("r62_col" : RegName)),
   (("r60_group" : RegName), ("r62_group" : RegName)),
   (("r60_lane" : RegName), ("r62_lane" : RegName)),
   (("r60_left" : RegName), ("r62_left" : RegName)),
   (("r60_right" : RegName), ("r62_right" : RegName)),
   (("r60_row" : RegName), ("r62_row" : RegName)),
   (("r60_value" : RegName), ("r62_value" : RegName)),
   (("r61_col" : RegName), ("r63_col" : RegName)),
   (("r61_group" : RegName), ("r63_group" : RegName)),
   (("r61_lane" : RegName), ("r63_lane" : RegName)),
   (("r61_left" : RegName), ("r63_left" : RegName)),
   (("r61_right" : RegName), ("r63_right" : RegName)),
   (("r61_row" : RegName), ("r63_row" : RegName)),
   (("r61_value" : RegName), ("r63_value" : RegName)),
   (("r62_col" : RegName), ("r60_col" : RegName)),
   (("r62_group" : RegName), ("r60_group" : RegName)),
   (("r62_lane" : RegName), ("r60_lane" : RegName)),
   (("r62_left" : RegName), ("r60_left" : RegName)),
   (("r62_right" : RegName), ("r60_right" : RegName)),
   (("r62_row" : RegName), ("r60_row" : RegName)),
   (("r62_value" : RegName), ("r60_value" : RegName)),
   (("r63_col" : RegName), ("r61_col" : RegName)),
   (("r63_group" : RegName), ("r61_group" : RegName)),
   (("r63_lane" : RegName), ("r61_lane" : RegName)),
   (("r63_left" : RegName), ("r61_left" : RegName)),
   (("r63_right" : RegName), ("r61_right" : RegName)),
   (("r63_row" : RegName), ("r61_row" : RegName)),
   (("r63_value" : RegName), ("r61_value" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vbmm" : RegionName), ("candidate_vbmm_2" : RegionName)),
   (("candidate_vbmm_1" : RegionName), ("candidate_vbmm_3" : RegionName)),
   (("candidate_vbmm_2" : RegionName), ("candidate_vbmm" : RegionName)),
   (("candidate_vbmm_3" : RegionName), ("candidate_vbmm_1" : RegionName)),
   (("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_5" : RegionName)),
   (("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_23" : RegionName)),
   (("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_22" : RegionName)),
   (("candidate_vto_copy_5" : RegionName), ("candidate_vto_copy_18" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_2", "candidate_vbmm_3", "candidate_vto_copy_23", "candidate_vto_copy_5"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadProductSource
