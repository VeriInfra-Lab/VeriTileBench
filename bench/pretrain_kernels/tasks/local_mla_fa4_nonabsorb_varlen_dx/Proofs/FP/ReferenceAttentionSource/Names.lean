import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_wgrad.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  []

private def regionCycles : List (List RegionName) :=
  [[("vto_copy_18" : RegionName), ("vto_copy_5" : RegionName), ("vto_copy_24" : RegionName), ("vto_copy_23" : RegionName), ("vto_copy_22" : RegionName), ("vto_copy_21" : RegionName), ("vto_copy_20" : RegionName), ("vto_copy_19" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["input0", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vbmm", "vcat_4", "vcat_5", "vcat_6", "vcat_7", "vmean"]

private def ports1 : List RegionName :=
  ["vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16"]

private def ports2 : List RegionName :=
  ["vmul_17", "vmul_18", "vmul_19", "vmul_20", "vmul_21", "vmul_9", "vpow_2", "vpow_3", "vrsqrt", "vrsqrt_1", "vsoftmax", "vsub_4"]

private def ports3 : List RegionName :=
  ["vsub_5", "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_15", "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23"]

private def ports4 : List RegionName :=
  ["vto_copy_24", "vto_copy_3", "vto_copy_4", "vwhere"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceAttentionSource
