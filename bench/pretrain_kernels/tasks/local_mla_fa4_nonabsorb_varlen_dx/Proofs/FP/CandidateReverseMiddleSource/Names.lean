import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateReverseMiddleSource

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
  [[("r107_col" : RegName), ("r110_col" : RegName)],
   [("r107_group" : RegName), ("r110_group" : RegName)],
   [("r107_lane" : RegName), ("r110_lane" : RegName), ("r113_lane" : RegName), ("r116_lane" : RegName)],
   [("r107_left" : RegName), ("r110_left" : RegName)],
   [("r107_right" : RegName), ("r110_right" : RegName)],
   [("r107_row" : RegName), ("r110_row" : RegName)],
   [("r107_value" : RegName), ("r110_value" : RegName), ("r113_value" : RegName), ("r116_value" : RegName)],
   [("r108_col" : RegName), ("r111_col" : RegName)],
   [("r108_group" : RegName), ("r111_group" : RegName)],
   [("r108_lane" : RegName), ("r111_lane" : RegName)],
   [("r108_left" : RegName), ("r111_left" : RegName)],
   [("r108_right" : RegName), ("r111_right" : RegName)],
   [("r108_row" : RegName), ("r111_row" : RegName)],
   [("r108_value" : RegName), ("r111_value" : RegName), ("r114_value" : RegName)],
   [("r109_value" : RegName), ("r112_value" : RegName), ("r115_value" : RegName)],
   [("r109_z" : RegName), ("r112_z" : RegName), ("r115_z" : RegName)],
   [("r110_dot_grad" : RegName), ("r113_dot_grad" : RegName)],
   [("r110_row_grad" : RegName), ("r113_row_grad" : RegName)],
   [("r110_row_values" : RegName), ("r113_row_values" : RegName)],
   [("r110_weighted" : RegName), ("r113_weighted" : RegName)],
   [("r110_z" : RegName), ("r113_z" : RegName)],
   [("r111_z" : RegName), ("r114_z" : RegName)],
   [("r113_col" : RegName), ("r116_col" : RegName)],
   [("r113_group" : RegName), ("r116_group" : RegName)],
   [("r113_left" : RegName), ("r116_left" : RegName)],
   [("r113_right" : RegName), ("r116_right" : RegName)],
   [("r113_row" : RegName), ("r116_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vbmm_11" : RegionName), ("candidate_vbmm_12" : RegionName), ("candidate_vbmm_13" : RegionName), ("candidate_vbmm_14" : RegionName)],
   [("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_28" : RegionName), ("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_26" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vgt_1", "candidate_vmasked_fill_4", "candidate_vmm_4", "candidate_vmul_25", "candidate_vsoftmax_1", "candidate_vsoftmax_backward_data_1", "candidate_vto_copy_26", "candidate_vto_copy_28"]

private def ports1 : List RegionName :=
  ["candidate_vto_copy_34"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateReverseMiddleSource
