import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateCastPreludeSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_wgrad.Kernels.original.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  []

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd" : RegionName), ("vadd" : RegionName)],
   [("candidate_vadd_1" : RegionName), ("vadd_1" : RegionName)],
   [("candidate_vmul" : RegionName), ("vmul" : RegionName)],
   [("candidate_vmul_1" : RegionName), ("vmul_1" : RegionName)],
   [("candidate_vmul_2" : RegionName), ("vmul_2" : RegionName)],
   [("candidate_vmul_3" : RegionName), ("vmul_3" : RegionName)],
   [("candidate_vmul_4" : RegionName), ("vmul_4" : RegionName)],
   [("candidate_vmul_5" : RegionName), ("vmul_5" : RegionName)],
   [("candidate_vmul_6" : RegionName), ("vmul_6" : RegionName)],
   [("candidate_vto_copy" : RegionName), ("vto_copy" : RegionName)],
   [("candidate_vto_copy_1" : RegionName), ("vto_copy_1" : RegionName)],
   [("candidate_vto_copy_2" : RegionName), ("vto_copy_2" : RegionName)],
   [("candidate_vto_copy_3" : RegionName), ("vto_copy_3" : RegionName)],
   [("candidate_vto_copy_4" : RegionName), ("vto_copy_4" : RegionName)],
   [("candidate_vto_copy_6" : RegionName), ("vto_copy_6" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "vadd", "vadd_1", "vmul", "vmul_1", "vmul_2"]

private def ports1 : List RegionName :=
  ["vmul_3", "vmul_4", "vmul_5", "vmul_6", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4", "vto_copy_6"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateCastPreludeSource
