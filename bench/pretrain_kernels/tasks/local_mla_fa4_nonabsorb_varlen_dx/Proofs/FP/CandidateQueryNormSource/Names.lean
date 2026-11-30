import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateQueryNormSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_absorb_fwd.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r17_value" : RegName), ("r30_value" : RegName)],
   [("r17_z" : RegName), ("r30_z" : RegName)],
   [("r18_value" : RegName), ("r31_value" : RegName)],
   [("r18_z" : RegName), ("r31_z" : RegName)],
   [("r19_lane" : RegName), ("r32_lane" : RegName)],
   [("r19_value" : RegName), ("r32_value" : RegName)],
   [("r19_z" : RegName), ("r32_z" : RegName)],
   [("r20_value" : RegName), ("r33_value" : RegName)],
   [("r20_z" : RegName), ("r33_z" : RegName)],
   [("r21_value" : RegName), ("r34_value" : RegName)],
   [("r21_z" : RegName), ("r34_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_2" : RegionName), ("candidate_vadd_3" : RegionName)],
   [("candidate_vpow_2" : RegionName), ("candidate_vpow_3" : RegionName)],
   [("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_20" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports : List RegionName :=
  ["candidate_vadd_3", "candidate_vmean", "candidate_vmm", "candidate_vpow_3", "candidate_vrsqrt", "candidate_vto_copy_20"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateQueryNormSource
