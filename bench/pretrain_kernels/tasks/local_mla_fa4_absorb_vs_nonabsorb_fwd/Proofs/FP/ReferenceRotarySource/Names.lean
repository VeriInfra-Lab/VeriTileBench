import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceRotarySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r35_value" : RegName), ("r50_value" : RegName), ("r47_value" : RegName), ("r44_value" : RegName), ("r41_value" : RegName), ("r38_value" : RegName)],
   [("r35_z" : RegName), ("r50_z" : RegName), ("r47_z" : RegName), ("r44_z" : RegName), ("r41_z" : RegName), ("r38_z" : RegName)],
   [("r36_value" : RegName), ("r51_value" : RegName), ("r48_value" : RegName), ("r45_value" : RegName), ("r42_value" : RegName), ("r39_value" : RegName)],
   [("r36_z" : RegName), ("r51_z" : RegName), ("r48_z" : RegName), ("r45_z" : RegName), ("r42_z" : RegName), ("r39_z" : RegName)],
   [("r37_value" : RegName), ("r49_value" : RegName), ("r46_value" : RegName), ("r43_value" : RegName), ("r40_value" : RegName)],
   [("r37_z" : RegName), ("r49_z" : RegName), ("r46_z" : RegName), ("r43_z" : RegName), ("r40_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  []

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["vadd_4", "vadd_5", "vcat", "vcat_1", "vmm_1", "vmm_2", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16"]

private def ports1 : List RegionName :=
  ["vmul_17", "vmul_18", "vsub", "vsub_1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceRotarySource
