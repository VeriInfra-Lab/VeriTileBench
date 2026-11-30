import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_fwd.Kernels.original.surfaceBody
abbrev target := local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.original.surfaceBody
abbrev former := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
abbrev limits := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r18_col" : RegName), ("r32_col" : RegName)],
   [("r18_lane" : RegName), ("r32_lane" : RegName)],
   [("r18_left" : RegName), ("r32_left" : RegName)],
   [("r18_right" : RegName), ("r32_right" : RegName)],
   [("r18_row" : RegName), ("r32_row" : RegName)],
   [("r18_value" : RegName), ("r32_value" : RegName), ("r46_value" : RegName)],
   [("r19_value" : RegName), ("r33_value" : RegName), ("r47_value" : RegName)],
   [("r19_z" : RegName), ("r33_z" : RegName), ("r47_z" : RegName)],
   [("r20_value" : RegName), ("r34_value" : RegName), ("r48_value" : RegName)],
   [("r20_z" : RegName), ("r34_z" : RegName), ("r48_z" : RegName)],
   [("r21_lane" : RegName), ("r35_lane" : RegName)],
   [("r21_value" : RegName), ("r35_value" : RegName), ("r49_value" : RegName)],
   [("r21_z" : RegName), ("r35_z" : RegName), ("r49_z" : RegName)],
   [("r22_value" : RegName), ("r36_value" : RegName), ("r50_value" : RegName)],
   [("r22_z" : RegName), ("r36_z" : RegName), ("r50_z" : RegName)],
   [("r23_value" : RegName), ("r37_value" : RegName), ("r51_value" : RegName)],
   [("r23_z" : RegName), ("r37_z" : RegName)],
   [("r24_value" : RegName), ("r38_value" : RegName)],
   [("r24_z" : RegName), ("r38_z" : RegName)],
   [("r25_value" : RegName), ("r39_value" : RegName)],
   [("r25_z" : RegName), ("r39_z" : RegName)],
   [("r26_value" : RegName), ("r40_value" : RegName)],
   [("r26_z" : RegName), ("r40_z" : RegName)],
   [("r27_col" : RegName), ("r41_col" : RegName)],
   [("r27_lane" : RegName), ("r41_lane" : RegName)],
   [("r27_left" : RegName), ("r41_left" : RegName)],
   [("r27_right" : RegName), ("r41_right" : RegName)],
   [("r27_row" : RegName), ("r41_row" : RegName)],
   [("r27_value" : RegName), ("r41_value" : RegName)],
   [("r28_col" : RegName), ("r42_col" : RegName)],
   [("r28_lane" : RegName), ("r42_lane" : RegName)],
   [("r28_left" : RegName), ("r42_left" : RegName)],
   [("r28_right" : RegName), ("r42_right" : RegName)],
   [("r28_row" : RegName), ("r42_row" : RegName)],
   [("r28_value" : RegName), ("r42_value" : RegName)],
   [("r29_value" : RegName), ("r43_value" : RegName)],
   [("r29_z" : RegName), ("r43_z" : RegName)],
   [("r30_value" : RegName), ("r44_value" : RegName)],
   [("r30_z" : RegName), ("r44_z" : RegName)],
   [("r31_lane" : RegName), ("r45_lane" : RegName)],
   [("r31_value" : RegName), ("r45_value" : RegName)],
   [("r31_z" : RegName), ("r45_z" : RegName)],
   [("r32_z" : RegName), ("r46_z" : RegName)],
   [("r37_col" : RegName), ("r51_col" : RegName)],
   [("r37_lane" : RegName), ("r51_lane" : RegName)],
   [("r37_left" : RegName), ("r51_left" : RegName)],
   [("r37_right" : RegName), ("r51_right" : RegName)],
   [("r37_row" : RegName), ("r51_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("vmul_10" : RegionName), ("vmul_16" : RegionName)],
   [("vmul_13" : RegionName), ("vmul_7" : RegionName)],
   [("vmul_14" : RegionName), ("vmul_8" : RegionName)],
   [("vmul_15" : RegionName), ("vmul_9" : RegionName)],
   [("vpow_1" : RegionName), ("vpow_3" : RegionName)],
   [("vpow_2" : RegionName), ("vpow_4" : RegionName)],
   [("vto_copy_16" : RegionName), ("vto_copy_20" : RegionName)],
   [("vto_copy_17" : RegionName), ("vto_copy_21" : RegionName)],
   [("vto_copy_18" : RegionName), ("vto_copy_22" : RegionName)],
   [("vto_copy_19" : RegionName), ("vto_copy_23" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["input0", "vadd_2", "vadd_3", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmul_10", "vmul_7", "vmul_8"]

private def ports1 : List RegionName :=
  ["vmul_9", "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1", "vto_copy", "vto_copy_1", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19", "vto_copy_2"]

private def ports2 : List RegionName :=
  ["vto_copy_3", "vto_copy_4", "vto_copy_5"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.DonorReferenceProjectionSource
