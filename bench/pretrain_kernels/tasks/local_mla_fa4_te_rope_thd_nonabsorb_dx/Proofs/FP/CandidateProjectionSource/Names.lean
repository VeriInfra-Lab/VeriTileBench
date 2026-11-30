import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r16_col" : RegName), ("r29_col" : RegName)],
   [("r16_lane" : RegName), ("r42_lane" : RegName), ("r29_lane" : RegName)],
   [("r16_left" : RegName), ("r29_left" : RegName)],
   [("r16_right" : RegName), ("r29_right" : RegName)],
   [("r16_row" : RegName), ("r29_row" : RegName)],
   [("r16_value" : RegName), ("r42_value" : RegName), ("r29_value" : RegName)],
   [("r17_value" : RegName), ("r43_value" : RegName), ("r30_value" : RegName)],
   [("r17_z" : RegName), ("r43_z" : RegName), ("r30_z" : RegName)],
   [("r18_value" : RegName), ("r44_value" : RegName), ("r31_value" : RegName)],
   [("r18_z" : RegName), ("r44_z" : RegName), ("r31_z" : RegName)],
   [("r19_lane" : RegName), ("r32_lane" : RegName)],
   [("r19_value" : RegName), ("r45_value" : RegName), ("r32_value" : RegName)],
   [("r19_z" : RegName), ("r45_z" : RegName), ("r32_z" : RegName)],
   [("r20_value" : RegName), ("r46_value" : RegName), ("r33_value" : RegName)],
   [("r20_z" : RegName), ("r46_z" : RegName), ("r33_z" : RegName)],
   [("r21_value" : RegName), ("r47_value" : RegName), ("r34_value" : RegName)],
   [("r21_z" : RegName), ("r47_z" : RegName), ("r34_z" : RegName)],
   [("r22_value" : RegName), ("r35_value" : RegName)],
   [("r22_z" : RegName), ("r35_z" : RegName)],
   [("r23_value" : RegName), ("r36_value" : RegName)],
   [("r23_z" : RegName), ("r36_z" : RegName)],
   [("r24_value" : RegName), ("r37_value" : RegName)],
   [("r24_z" : RegName), ("r37_z" : RegName)],
   [("r25_col" : RegName), ("r38_col" : RegName)],
   [("r25_lane" : RegName), ("r38_lane" : RegName)],
   [("r25_left" : RegName), ("r38_left" : RegName)],
   [("r25_right" : RegName), ("r38_right" : RegName)],
   [("r25_row" : RegName), ("r38_row" : RegName)],
   [("r25_value" : RegName), ("r38_value" : RegName)],
   [("r26_col" : RegName), ("r39_col" : RegName)],
   [("r26_lane" : RegName), ("r39_lane" : RegName)],
   [("r26_left" : RegName), ("r39_left" : RegName)],
   [("r26_right" : RegName), ("r39_right" : RegName)],
   [("r26_row" : RegName), ("r39_row" : RegName)],
   [("r26_value" : RegName), ("r39_value" : RegName)],
   [("r27_value" : RegName), ("r40_value" : RegName)],
   [("r27_z" : RegName), ("r40_z" : RegName)],
   [("r28_value" : RegName), ("r41_value" : RegName)],
   [("r28_z" : RegName), ("r41_z" : RegName)],
   [("r29_z" : RegName), ("r42_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_2" : RegionName), ("candidate_vadd_3" : RegionName), ("candidate_vadd_4" : RegionName)],
   [("candidate_vmul_10" : RegionName), ("candidate_vmul_14" : RegionName)],
   [("candidate_vmul_11" : RegionName), ("candidate_vmul_15" : RegionName)],
   [("candidate_vmul_12" : RegionName), ("candidate_vmul_16" : RegionName)],
   [("candidate_vmul_13" : RegionName), ("candidate_vmul_9" : RegionName)],
   [("candidate_vpow_2" : RegionName), ("candidate_vpow_3" : RegionName), ("candidate_vpow_4" : RegionName)],
   [("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_22" : RegionName)],
   [("candidate_vto_copy_19" : RegionName), ("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_23" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_2", "candidate_vadd_3", "candidate_vmean", "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_9", "candidate_vpow_2"]

private def ports1 : List RegionName :=
  ["candidate_vpow_3", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_3", "candidate_vto_copy_4"]

private def ports2 : List RegionName :=
  ["input0"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateProjectionSource
