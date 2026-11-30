import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceProjectionSource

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
  [[("r16_col" : RegName), ("r18_col" : RegName)],
   [("r16_lane" : RegName), ("r18_lane" : RegName)],
   [("r16_left" : RegName), ("r18_left" : RegName)],
   [("r16_right" : RegName), ("r18_right" : RegName)],
   [("r16_row" : RegName), ("r18_row" : RegName)],
   [("r16_value" : RegName), ("r36_value" : RegName), ("r34_value" : RegName), ("r32_value" : RegName), ("r30_value" : RegName), ("r28_value" : RegName), ("r26_value" : RegName), ("r24_value" : RegName), ("r22_value" : RegName), ("r20_value" : RegName), ("r18_value" : RegName)],
   [("r17_value" : RegName), ("r35_value" : RegName), ("r33_value" : RegName), ("r31_value" : RegName), ("r29_value" : RegName), ("r27_value" : RegName), ("r25_value" : RegName), ("r23_value" : RegName), ("r21_value" : RegName), ("r19_value" : RegName)],
   [("r17_z" : RegName), ("r25_z" : RegName), ("r23_z" : RegName), ("r21_z" : RegName), ("r19_z" : RegName)],
   [("r18_z" : RegName), ("r26_z" : RegName), ("r24_z" : RegName), ("r22_z" : RegName), ("r20_z" : RegName)],
   [("r19_lane" : RegName), ("r21_lane" : RegName)],
   [("r25_col" : RegName), ("r27_col" : RegName)],
   [("r25_lane" : RegName), ("r27_lane" : RegName)],
   [("r25_left" : RegName), ("r27_left" : RegName)],
   [("r25_right" : RegName), ("r27_right" : RegName)],
   [("r25_row" : RegName), ("r27_row" : RegName)],
   [("r26_col" : RegName), ("r28_col" : RegName)],
   [("r26_lane" : RegName), ("r28_lane" : RegName)],
   [("r26_left" : RegName), ("r28_left" : RegName)],
   [("r26_right" : RegName), ("r28_right" : RegName)],
   [("r26_row" : RegName), ("r28_row" : RegName)],
   [("r27_z" : RegName), ("r35_z" : RegName), ("r33_z" : RegName), ("r31_z" : RegName), ("r29_z" : RegName)],
   [("r28_z" : RegName), ("r36_z" : RegName), ("r34_z" : RegName), ("r32_z" : RegName), ("r30_z" : RegName)],
   [("r29_lane" : RegName), ("r31_lane" : RegName)]]

private def regionCycles : List (List RegionName) :=
  []

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["input0", "vadd_2", "vadd_3", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmul_10", "vmul_7", "vmul_8", "vmul_9"]

private def ports1 : List RegionName :=
  ["vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1", "vto_copy", "vto_copy_1", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_3"]

private def ports2 : List RegionName :=
  ["vto_copy_4"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceProjectionSource
