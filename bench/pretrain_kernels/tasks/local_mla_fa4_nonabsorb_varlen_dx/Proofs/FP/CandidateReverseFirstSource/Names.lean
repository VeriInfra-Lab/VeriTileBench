import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateReverseFirstSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_wgrad.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r119_col" : RegName), ("r126_col" : RegName)],
   [("r119_group" : RegName), ("r126_group" : RegName)],
   [("r119_lane" : RegName), ("r126_lane" : RegName)],
   [("r119_left" : RegName), ("r126_left" : RegName)],
   [("r119_right" : RegName), ("r126_right" : RegName)],
   [("r119_row" : RegName), ("r126_row" : RegName)],
   [("r119_value" : RegName), ("r126_value" : RegName)],
   [("r120_col" : RegName), ("r127_col" : RegName)],
   [("r120_group" : RegName), ("r127_group" : RegName)],
   [("r120_lane" : RegName), ("r127_lane" : RegName)],
   [("r120_left" : RegName), ("r127_left" : RegName)],
   [("r120_right" : RegName), ("r127_right" : RegName)],
   [("r120_row" : RegName), ("r127_row" : RegName)],
   [("r120_value" : RegName), ("r127_value" : RegName)],
   [("r121_value" : RegName), ("r128_value" : RegName)],
   [("r121_z" : RegName), ("r128_z" : RegName)],
   [("r122_dot_grad" : RegName), ("r129_dot_grad" : RegName)],
   [("r122_lane" : RegName), ("r129_lane" : RegName)],
   [("r122_row_grad" : RegName), ("r129_row_grad" : RegName)],
   [("r122_row_values" : RegName), ("r129_row_values" : RegName)],
   [("r122_value" : RegName), ("r129_value" : RegName)],
   [("r122_weighted" : RegName), ("r129_weighted" : RegName)],
   [("r122_z" : RegName), ("r129_z" : RegName)],
   [("r123_value" : RegName), ("r130_value" : RegName)],
   [("r123_z" : RegName), ("r130_z" : RegName)],
   [("r124_value" : RegName), ("r131_value" : RegName)],
   [("r124_z" : RegName), ("r131_z" : RegName)],
   [("r125_col" : RegName), ("r132_col" : RegName)],
   [("r125_group" : RegName), ("r132_group" : RegName)],
   [("r125_lane" : RegName), ("r132_lane" : RegName)],
   [("r125_left" : RegName), ("r132_left" : RegName)],
   [("r125_right" : RegName), ("r132_right" : RegName)],
   [("r125_row" : RegName), ("r132_row" : RegName)],
   [("r125_value" : RegName), ("r132_value" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vbmm_14" : RegionName), ("candidate_vbmm_16" : RegionName), ("candidate_vbmm_18" : RegionName)],
   [("candidate_vbmm_15" : RegionName), ("candidate_vbmm_17" : RegionName)],
   [("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_23" : RegionName)],
   [("candidate_vto_copy_36" : RegionName), ("candidate_vto_copy_37" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vgt", "candidate_vmasked_fill_5", "candidate_vmm_4", "candidate_vmul_26", "candidate_vsoftmax", "candidate_vsoftmax_backward_data_2", "candidate_vto_copy_23", "candidate_vto_copy_25"]

private def ports1 : List RegionName :=
  ["candidate_vto_copy_36"]

private def ports : List RegionName :=
  ports0 ++ ports1

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateReverseFirstSource
