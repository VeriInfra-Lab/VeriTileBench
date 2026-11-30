import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.ReferencePositionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_mtp_absorb_fwd.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r15_value" : RegName), ("r40_value" : RegName)),
   (("r15_z" : RegName), ("r23_z" : RegName)),
   (("r16_value" : RegName), ("r15_value" : RegName)),
   (("r16_z" : RegName), ("r15_z" : RegName)),
   (("r17_value" : RegName), ("r16_value" : RegName)),
   (("r17_z" : RegName), ("r16_z" : RegName)),
   (("r18_value" : RegName), ("r17_value" : RegName)),
   (("r18_z" : RegName), ("r17_z" : RegName)),
   (("r19_value" : RegName), ("r18_value" : RegName)),
   (("r19_z" : RegName), ("r18_z" : RegName)),
   (("r20_value" : RegName), ("r19_value" : RegName)),
   (("r20_z" : RegName), ("r19_z" : RegName)),
   (("r21_value" : RegName), ("r20_value" : RegName)),
   (("r21_z" : RegName), ("r20_z" : RegName)),
   (("r22_value" : RegName), ("r21_value" : RegName)),
   (("r22_z" : RegName), ("r21_z" : RegName)),
   (("r23_col" : RegName), ("r24_col" : RegName)),
   (("r23_group" : RegName), ("r24_group" : RegName)),
   (("r23_lane" : RegName), ("r24_lane" : RegName)),
   (("r23_left" : RegName), ("r24_left" : RegName)),
   (("r23_right" : RegName), ("r24_right" : RegName)),
   (("r23_row" : RegName), ("r24_row" : RegName)),
   (("r23_value" : RegName), ("r22_value" : RegName)),
   (("r23_z" : RegName), ("r22_z" : RegName)),
   (("r24_col" : RegName), ("r23_col" : RegName)),
   (("r24_group" : RegName), ("r23_group" : RegName)),
   (("r24_lane" : RegName), ("r23_lane" : RegName)),
   (("r24_left" : RegName), ("r23_left" : RegName)),
   (("r24_right" : RegName), ("r23_right" : RegName)),
   (("r24_row" : RegName), ("r23_row" : RegName)),
   (("r24_value" : RegName), ("r23_value" : RegName)),
   (("r24_z" : RegName), ("r40_z" : RegName)),
   (("r25_value" : RegName), ("r24_value" : RegName)),
   (("r25_z" : RegName), ("r24_z" : RegName)),
   (("r26_value" : RegName), ("r25_value" : RegName)),
   (("r26_z" : RegName), ("r25_z" : RegName)),
   (("r27_value" : RegName), ("r26_value" : RegName)),
   (("r27_z" : RegName), ("r26_z" : RegName)),
   (("r28_value" : RegName), ("r27_value" : RegName)),
   (("r28_z" : RegName), ("r27_z" : RegName)),
   (("r29_value" : RegName), ("r28_value" : RegName)),
   (("r29_z" : RegName), ("r28_z" : RegName)),
   (("r30_value" : RegName), ("r29_value" : RegName)),
   (("r30_z" : RegName), ("r29_z" : RegName)),
   (("r31_value" : RegName), ("r30_value" : RegName)),
   (("r31_z" : RegName), ("r30_z" : RegName)),
   (("r32_value" : RegName), ("r31_value" : RegName)),
   (("r32_z" : RegName), ("r31_z" : RegName)),
   (("r33_value" : RegName), ("r32_value" : RegName)),
   (("r33_z" : RegName), ("r32_z" : RegName)),
   (("r34_value" : RegName), ("r33_value" : RegName)),
   (("r34_z" : RegName), ("r33_z" : RegName)),
   (("r35_lane" : RegName), ("r36_lane" : RegName)),
   (("r35_value" : RegName), ("r34_value" : RegName)),
   (("r35_z" : RegName), ("r34_z" : RegName)),
   (("r36_lane" : RegName), ("r35_lane" : RegName)),
   (("r36_value" : RegName), ("r35_value" : RegName)),
   (("r36_z" : RegName), ("r35_z" : RegName)),
   (("r37_value" : RegName), ("r36_value" : RegName)),
   (("r37_z" : RegName), ("r36_z" : RegName)),
   (("r38_value" : RegName), ("r37_value" : RegName)),
   (("r38_z" : RegName), ("r37_z" : RegName)),
   (("r39_value" : RegName), ("r38_value" : RegName)),
   (("r39_z" : RegName), ("r38_z" : RegName)),
   (("r40_value" : RegName), ("r39_value" : RegName)),
   (("r40_z" : RegName), ("r39_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  []

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["vadd_2", "vbitwise_and", "vbmm", "vcat", "vcat_1", "vcat_3", "vcos", "vcumsum_1", "vdiv", "veq", "vmul_10", "vmul_7", "vmul_9", "vne", "vpow_1", "vreciprocal", "vsin", "vsub", "vsub_1", "vto_copy_14", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vtril", "vwhere"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.ReferencePositionSource
