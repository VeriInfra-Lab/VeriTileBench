import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedWriteSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_varlen_wgrad.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_varlen_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r176_col" : RegName), ("r190_col" : RegName)),
   (("r176_group" : RegName), ("r190_group" : RegName)),
   (("r176_lane" : RegName), ("r190_lane" : RegName)),
   (("r176_left" : RegName), ("r190_left" : RegName)),
   (("r176_right" : RegName), ("r190_right" : RegName)),
   (("r176_row" : RegName), ("r190_row" : RegName)),
   (("r176_value" : RegName), ("r190_value" : RegName)),
   (("r177_col" : RegName), ("r191_col" : RegName)),
   (("r177_group" : RegName), ("r191_group" : RegName)),
   (("r177_lane" : RegName), ("r191_lane" : RegName)),
   (("r177_left" : RegName), ("r191_left" : RegName)),
   (("r177_right" : RegName), ("r191_right" : RegName)),
   (("r177_row" : RegName), ("r191_row" : RegName)),
   (("r177_value" : RegName), ("r191_value" : RegName)),
   (("r178_value" : RegName), ("r192_value" : RegName)),
   (("r178_z" : RegName), ("r192_z" : RegName)),
   (("r190_col" : RegName), ("r176_col" : RegName)),
   (("r190_group" : RegName), ("r176_group" : RegName)),
   (("r190_lane" : RegName), ("r176_lane" : RegName)),
   (("r190_left" : RegName), ("r176_left" : RegName)),
   (("r190_right" : RegName), ("r176_right" : RegName)),
   (("r190_row" : RegName), ("r176_row" : RegName)),
   (("r190_value" : RegName), ("r176_value" : RegName)),
   (("r191_col" : RegName), ("r177_col" : RegName)),
   (("r191_group" : RegName), ("r177_group" : RegName)),
   (("r191_lane" : RegName), ("r177_lane" : RegName)),
   (("r191_left" : RegName), ("r177_left" : RegName)),
   (("r191_right" : RegName), ("r177_right" : RegName)),
   (("r191_row" : RegName), ("r177_row" : RegName)),
   (("r191_value" : RegName), ("r177_value" : RegName)),
   (("r192_value" : RegName), ("r178_value" : RegName)),
   (("r192_z" : RegName), ("r178_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vbmm_24" : RegionName), ("candidate_vbmm_30" : RegionName)),
   (("candidate_vbmm_25" : RegionName), ("candidate_vbmm_31" : RegionName)),
   (("candidate_vbmm_30" : RegionName), ("candidate_vbmm_24" : RegionName)),
   (("candidate_vbmm_31" : RegionName), ("candidate_vbmm_25" : RegionName)),
   (("candidate_vcat_11" : RegionName), ("candidate_vcat_14" : RegionName)),
   (("candidate_vcat_12" : RegionName), ("candidate_vcat_11" : RegionName)),
   (("candidate_vcat_13" : RegionName), ("candidate_vcat_12" : RegionName)),
   (("candidate_vcat_14" : RegionName), ("candidate_vcat_13" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_30", "candidate_vbmm_31", "candidate_vcat_12", "candidate_vcat_13", "candidate_vcat_14", "candidate_vto_copy_22", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedWriteSource
