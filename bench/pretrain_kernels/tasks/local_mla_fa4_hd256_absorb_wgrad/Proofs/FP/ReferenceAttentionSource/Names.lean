import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000

private def registers : List (RegName × RegName) :=
  [("r15_value", "r57_value"),
   ("r15_z", "r27_z"),
   ("r16_value", "r58_value"),
   ("r16_z", "r18_z"),
   ("r17_value", "r15_value"),
   ("r17_z", "r15_z"),
   ("r18_col", "r20_col"),
   ("r18_lane", "r20_lane"),
   ("r18_left", "r20_left"),
   ("r18_right", "r20_right"),
   ("r18_row", "r20_row"),
   ("r18_value", "r16_value"),
   ("r18_z", "r16_z"),
   ("r19_value", "r17_value"),
   ("r19_z", "r17_z"),
   ("r20_col", "r18_col"),
   ("r20_lane", "r18_lane"),
   ("r20_left", "r18_left"),
   ("r20_right", "r18_right"),
   ("r20_row", "r18_row"),
   ("r20_value", "r18_value"),
   ("r20_z", "r28_z"),
   ("r21_lane", "r23_lane"),
   ("r21_value", "r19_value"),
   ("r21_z", "r19_z"),
   ("r22_value", "r20_value"),
   ("r22_z", "r20_z"),
   ("r23_lane", "r21_lane"),
   ("r23_value", "r21_value"),
   ("r23_z", "r21_z"),
   ("r24_value", "r22_value"),
   ("r24_z", "r22_z"),
   ("r25_value", "r23_value"),
   ("r25_z", "r23_z"),
   ("r26_value", "r24_value"),
   ("r26_z", "r24_z"),
   ("r27_col", "r29_col"),
   ("r27_lane", "r29_lane"),
   ("r27_left", "r29_left"),
   ("r27_right", "r29_right"),
   ("r27_row", "r29_row"),
   ("r27_value", "r25_value"),
   ("r27_z", "r25_z"),
   ("r28_col", "r30_col"),
   ("r28_lane", "r30_lane"),
   ("r28_left", "r30_left"),
   ("r28_right", "r30_right"),
   ("r28_row", "r30_row"),
   ("r28_value", "r26_value"),
   ("r28_z", "r26_z"),
   ("r29_col", "r27_col"),
   ("r29_lane", "r27_lane"),
   ("r29_left", "r27_left"),
   ("r29_right", "r27_right"),
   ("r29_row", "r27_row"),
   ("r29_value", "r27_value"),
   ("r29_z", "r37_z"),
   ("r30_col", "r28_col"),
   ("r30_lane", "r28_lane"),
   ("r30_left", "r28_left"),
   ("r30_right", "r28_right"),
   ("r30_row", "r28_row"),
   ("r30_value", "r28_value"),
   ("r30_z", "r54_z"),
   ("r31_lane", "r33_lane"),
   ("r31_value", "r29_value"),
   ("r31_z", "r29_z"),
   ("r32_value", "r30_value"),
   ("r32_z", "r30_z"),
   ("r33_lane", "r31_lane"),
   ("r33_value", "r31_value"),
   ("r33_z", "r31_z"),
   ("r34_value", "r32_value"),
   ("r34_z", "r32_z"),
   ("r35_value", "r33_value"),
   ("r35_z", "r33_z"),
   ("r36_value", "r34_value"),
   ("r36_z", "r34_z"),
   ("r37_col", "r39_col"),
   ("r37_lane", "r39_lane"),
   ("r37_left", "r39_left"),
   ("r37_right", "r39_right"),
   ("r37_row", "r39_row"),
   ("r37_value", "r35_value"),
   ("r37_z", "r35_z"),
   ("r38_value", "r36_value"),
   ("r38_z", "r36_z"),
   ("r39_col", "r37_col"),
   ("r39_lane", "r37_lane"),
   ("r39_left", "r37_left"),
   ("r39_right", "r37_right"),
   ("r39_row", "r37_row"),
   ("r39_value", "r37_value"),
   ("r39_z", "r57_z"),
   ("r40_value", "r38_value"),
   ("r40_z", "r38_z"),
   ("r41_value", "r39_value"),
   ("r41_z", "r39_z"),
   ("r42_value", "r40_value"),
   ("r42_z", "r40_z"),
   ("r43_value", "r41_value"),
   ("r43_z", "r41_z"),
   ("r44_value", "r42_value"),
   ("r44_z", "r42_z"),
   ("r45_value", "r43_value"),
   ("r45_z", "r43_z"),
   ("r46_value", "r44_value"),
   ("r46_z", "r44_z"),
   ("r47_value", "r45_value"),
   ("r47_z", "r45_z"),
   ("r48_value", "r46_value"),
   ("r48_z", "r46_z"),
   ("r49_value", "r47_value"),
   ("r49_z", "r47_z"),
   ("r50_value", "r48_value"),
   ("r50_z", "r48_z"),
   ("r51_value", "r49_value"),
   ("r51_z", "r49_z"),
   ("r52_value", "r50_value"),
   ("r52_z", "r50_z"),
   ("r53_value", "r51_value"),
   ("r53_z", "r51_z"),
   ("r54_col", "r56_col"),
   ("r54_group", "r56_group"),
   ("r54_lane", "r56_lane"),
   ("r54_left", "r56_left"),
   ("r54_right", "r56_right"),
   ("r54_row", "r56_row"),
   ("r54_value", "r52_value"),
   ("r54_z", "r52_z"),
   ("r55_value", "r53_value"),
   ("r55_z", "r53_z"),
   ("r56_col", "r54_col"),
   ("r56_group", "r54_group"),
   ("r56_lane", "r54_lane"),
   ("r56_left", "r54_left"),
   ("r56_right", "r54_right"),
   ("r56_row", "r54_row"),
   ("r56_value", "r54_value"),
   ("r56_z", "r58_z"),
   ("r57_value", "r55_value"),
   ("r57_z", "r55_z"),
   ("r58_value", "r56_value"),
   ("r58_z", "r56_z")]

private def regionStrings : List (String × String) :=
  [("vmul_10", "vmul_9"),
   ("vmul_11", "vmul_10"),
   ("vmul_12", "vmul_11"),
   ("vmul_13", "vmul_12"),
   ("vmul_14", "vmul_13"),
   ("vmul_15", "vmul_14"),
   ("vmul_16", "vmul_15"),
   ("vmul_17", "vmul_16"),
   ("vmul_18", "vmul_17"),
   ("vmul_19", "vmul_18"),
   ("vmul_20", "vmul_19"),
   ("vmul_7", "vmul_20"),
   ("vmul_8", "vmul_7"),
   ("vmul_9", "vmul_8"),
   ("vto_copy_16", "vto_copy_22"),
   ("vto_copy_17", "vto_copy_21"),
   ("vto_copy_18", "vto_copy_16"),
   ("vto_copy_19", "vto_copy_17"),
   ("vto_copy_20", "vto_copy_18"),
   ("vto_copy_21", "vto_copy_19"),
   ("vto_copy_22", "vto_copy_20")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map fun pair => (⟨pair.1⟩, ⟨pair.2⟩)

def names : Renaming :=
  ⟨RenamingTable.equivalence registers (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
abbrev limits := ExactPortBounds.bounds (IO.FP.io Word)
abbrev donorBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "vadd_2", "vadd_3", "vadd_4",
   "vadd_5", "vadd_6", "vbmm", "vcat",
   "vcat_1", "vcat_2", "vcat_3", "vmasked_fill",
   "vmean", "vmean_1", "vmm", "vmm_1",
   "vmm_2", "vmm_3", "vmul_10", "vmul_11",
   "vmul_12", "vmul_13", "vmul_14", "vmul_15",
   "vmul_16", "vmul_17", "vmul_18", "vmul_19",
   "vmul_20", "vmul_5", "vmul_8", "vmul_9",
   "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1",
   "vsub", "vsub_1", "vto_copy", "vto_copy_1",
   "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20",
   "vto_copy_21", "vto_copy_22", "vto_copy_3", "vto_copy_4",
   "vtriu"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r member)

theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

attribute [local irreducible] relabel in
theorem transfer (M : Algebra Word) (a b : List ComputeStmt) (s t : State Word)
    (binding : ProgramCorrespondence names a b)
    (bounded : Transfers M former (sourceBounds names limits) a)
    (old : Trace M former a (relabel names.symm s) t) :
    Trace M limits b s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) a bounded _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource
