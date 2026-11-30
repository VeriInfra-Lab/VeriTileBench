import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceGuardSource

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
  [[("r15_value" : RegName), ("r16_value" : RegName), ("r17_value" : RegName), ("r18_value" : RegName), ("r19_value" : RegName), ("r20_value" : RegName), ("r21_value" : RegName), ("r22_value" : RegName), ("r23_value" : RegName), ("r24_value" : RegName), ("r25_value" : RegName), ("r26_value" : RegName), ("r27_value" : RegName), ("r28_value" : RegName), ("r29_value" : RegName), ("r30_value" : RegName), ("r31_value" : RegName), ("r32_value" : RegName), ("r33_value" : RegName), ("r34_value" : RegName), ("r35_value" : RegName), ("r36_value" : RegName), ("r37_value" : RegName)],
   [("r15_z" : RegName), ("r16_z" : RegName), ("r17_z" : RegName), ("r18_z" : RegName), ("r19_z" : RegName), ("r20_z" : RegName), ("r21_z" : RegName), ("r22_z" : RegName), ("r23_z" : RegName), ("r24_z" : RegName), ("r25_z" : RegName), ("r26_z" : RegName), ("r27_z" : RegName), ("r28_z" : RegName), ("r29_z" : RegName), ("r30_z" : RegName), ("r31_z" : RegName), ("r32_z" : RegName), ("r33_z" : RegName), ("r34_z" : RegName), ("r35_z" : RegName), ("r36_z" : RegName), ("r37_z" : RegName)],
   [("r32_lane" : RegName), ("r33_lane" : RegName)]]

private def regionCycles : List (List RegionName) :=
  []

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["vbitwise_and", "vcat", "vcat_1", "vcat_2", "vcos", "vcumsum_1", "vdiv", "veq", "vindex", "vindex_1", "vmul_7", "vmul_8"]

private def ports1 : List RegionName :=
  ["vne", "vpow_1", "vreciprocal", "vsin", "vsub", "vsub_1", "vto_copy_14", "vto_copy_15", "vtril", "vwhere"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceGuardSource
