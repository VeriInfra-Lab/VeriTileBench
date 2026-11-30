import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000

private def registers : List (RegName × RegName) :=
  [("r15_value", "r63_value"),
   ("r15_z", "r25_z"),
   ("r16_col", "r18_col"),
   ("r16_lane", "r18_lane"),
   ("r16_left", "r18_left"),
   ("r16_right", "r18_right"),
   ("r16_row", "r18_row"),
   ("r16_value", "r62_value"),
   ("r17_value", "r15_value"),
   ("r17_z", "r15_z"),
   ("r18_col", "r16_col"),
   ("r18_lane", "r16_lane"),
   ("r18_left", "r16_left"),
   ("r18_right", "r16_right"),
   ("r18_row", "r16_row"),
   ("r18_value", "r16_value"),
   ("r18_z", "r26_z"),
   ("r19_lane", "r21_lane"),
   ("r19_value", "r17_value"),
   ("r19_z", "r17_z"),
   ("r20_value", "r18_value"),
   ("r20_z", "r18_z"),
   ("r21_lane", "r19_lane"),
   ("r21_value", "r19_value"),
   ("r21_z", "r19_z"),
   ("r22_value", "r20_value"),
   ("r22_z", "r20_z"),
   ("r23_value", "r21_value"),
   ("r23_z", "r21_z"),
   ("r24_value", "r22_value"),
   ("r24_z", "r22_z"),
   ("r25_col", "r27_col"),
   ("r25_lane", "r27_lane"),
   ("r25_left", "r27_left"),
   ("r25_right", "r27_right"),
   ("r25_row", "r27_row"),
   ("r25_value", "r23_value"),
   ("r25_z", "r23_z"),
   ("r26_col", "r28_col"),
   ("r26_lane", "r28_lane"),
   ("r26_left", "r28_left"),
   ("r26_right", "r28_right"),
   ("r26_row", "r28_row"),
   ("r26_value", "r24_value"),
   ("r26_z", "r24_z"),
   ("r27_col", "r25_col"),
   ("r27_lane", "r25_lane"),
   ("r27_left", "r25_left"),
   ("r27_right", "r25_right"),
   ("r27_row", "r25_row"),
   ("r27_value", "r25_value"),
   ("r27_z", "r49_z"),
   ("r28_col", "r26_col"),
   ("r28_lane", "r26_lane"),
   ("r28_left", "r26_left"),
   ("r28_right", "r26_right"),
   ("r28_row", "r26_row"),
   ("r28_value", "r26_value"),
   ("r28_z", "r50_z"),
   ("r29_lane", "r31_lane"),
   ("r29_value", "r27_value"),
   ("r29_z", "r27_z"),
   ("r30_value", "r28_value"),
   ("r30_z", "r28_z"),
   ("r31_lane", "r29_lane"),
   ("r31_value", "r29_value"),
   ("r31_z", "r29_z"),
   ("r32_value", "r30_value"),
   ("r32_z", "r30_z"),
   ("r33_value", "r31_value"),
   ("r33_z", "r31_z"),
   ("r34_value", "r32_value"),
   ("r34_z", "r32_z"),
   ("r35_value", "r33_value"),
   ("r35_z", "r33_z"),
   ("r36_value", "r34_value"),
   ("r36_z", "r34_z"),
   ("r37_value", "r35_value"),
   ("r37_z", "r35_z"),
   ("r38_value", "r36_value"),
   ("r38_z", "r36_z"),
   ("r39_value", "r37_value"),
   ("r39_z", "r37_z"),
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
   ("r49_col", "r53_col"),
   ("r49_lane", "r53_lane"),
   ("r49_left", "r53_left"),
   ("r49_right", "r53_right"),
   ("r49_row", "r53_row"),
   ("r49_value", "r47_value"),
   ("r49_z", "r47_z"),
   ("r50_col", "r52_col"),
   ("r50_group", "r52_group"),
   ("r50_lane", "r52_lane"),
   ("r50_left", "r52_left"),
   ("r50_right", "r52_right"),
   ("r50_row", "r52_row"),
   ("r50_value", "r48_value"),
   ("r50_z", "r48_z"),
   ("r51_col", "r49_col"),
   ("r51_group", "r53_group"),
   ("r51_lane", "r49_lane"),
   ("r51_left", "r49_left"),
   ("r51_right", "r49_right"),
   ("r51_row", "r49_row"),
   ("r51_value", "r49_value"),
   ("r52_col", "r50_col"),
   ("r52_group", "r50_group"),
   ("r52_lane", "r50_lane"),
   ("r52_left", "r50_left"),
   ("r52_right", "r50_right"),
   ("r52_row", "r50_row"),
   ("r52_value", "r50_value"),
   ("r52_z", "r56_z"),
   ("r53_col", "r51_col"),
   ("r53_group", "r51_group"),
   ("r53_lane", "r51_lane"),
   ("r53_left", "r51_left"),
   ("r53_right", "r51_right"),
   ("r53_row", "r51_row"),
   ("r53_value", "r51_value"),
   ("r53_z", "r63_z"),
   ("r54_value", "r52_value"),
   ("r54_z", "r52_z"),
   ("r55_value", "r53_value"),
   ("r55_z", "r53_z"),
   ("r56_col", "r58_col"),
   ("r56_group", "r58_group"),
   ("r56_lane", "r58_lane"),
   ("r56_left", "r58_left"),
   ("r56_right", "r58_right"),
   ("r56_row", "r58_row"),
   ("r56_value", "r54_value"),
   ("r56_z", "r54_z"),
   ("r57_value", "r55_value"),
   ("r57_z", "r55_z"),
   ("r58_col", "r56_col"),
   ("r58_group", "r56_group"),
   ("r58_lane", "r56_lane"),
   ("r58_left", "r56_left"),
   ("r58_right", "r56_right"),
   ("r58_row", "r56_row"),
   ("r58_value", "r56_value"),
   ("r58_z", "r62_z"),
   ("r59_value", "r57_value"),
   ("r59_z", "r57_z"),
   ("r60_value", "r58_value"),
   ("r60_z", "r58_z"),
   ("r61_value", "r59_value"),
   ("r61_z", "r59_z"),
   ("r62_value", "r60_value"),
   ("r62_z", "r60_z"),
   ("r63_value", "r61_value"),
   ("r63_z", "r61_z"),
   ("r66_value", "r74_value"),
   ("r66_z", "r74_z"),
   ("r67_value", "r75_value"),
   ("r67_z", "r75_z"),
   ("r68_col", "r72_col"),
   ("r68_group", "r72_group"),
   ("r68_lane", "r72_lane"),
   ("r68_left", "r72_left"),
   ("r68_right", "r72_right"),
   ("r68_row", "r72_row"),
   ("r68_value", "r76_value"),
   ("r69_value", "r77_value"),
   ("r69_z", "r77_z"),
   ("r70_value", "r66_value"),
   ("r70_z", "r66_z"),
   ("r71_value", "r67_value"),
   ("r71_z", "r67_z"),
   ("r72_col", "r68_col"),
   ("r72_group", "r68_group"),
   ("r72_lane", "r68_lane"),
   ("r72_left", "r68_left"),
   ("r72_right", "r68_right"),
   ("r72_row", "r68_row"),
   ("r72_value", "r68_value"),
   ("r72_z", "r76_z"),
   ("r73_value", "r69_value"),
   ("r73_z", "r69_z"),
   ("r74_value", "r70_value"),
   ("r74_z", "r70_z"),
   ("r75_value", "r71_value"),
   ("r75_z", "r71_z"),
   ("r76_value", "r72_value"),
   ("r76_z", "r72_z"),
   ("r77_value", "r73_value"),
   ("r77_z", "r73_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vcat_3", "candidate_vcat_5"),
   ("candidate_vcat_4", "candidate_vcat_6"),
   ("candidate_vcat_5", "candidate_vcat_3"),
   ("candidate_vcat_6", "candidate_vcat_4"),
   ("candidate_vmul_10", "candidate_vmul_9"),
   ("candidate_vmul_11", "candidate_vmul_10"),
   ("candidate_vmul_12", "candidate_vmul_11"),
   ("candidate_vmul_13", "candidate_vmul_12"),
   ("candidate_vmul_14", "candidate_vmul_13"),
   ("candidate_vmul_15", "candidate_vmul_14"),
   ("candidate_vmul_16", "candidate_vmul_15"),
   ("candidate_vmul_17", "candidate_vmul_16"),
   ("candidate_vmul_18", "candidate_vmul_17"),
   ("candidate_vmul_19", "candidate_vmul_18"),
   ("candidate_vmul_21", "candidate_vmul_23"),
   ("candidate_vmul_22", "candidate_vmul_21"),
   ("candidate_vmul_23", "candidate_vmul_22"),
   ("candidate_vmul_7", "candidate_vmul_19"),
   ("candidate_vmul_8", "candidate_vmul_7"),
   ("candidate_vmul_9", "candidate_vmul_8"),
   ("candidate_vto_copy_16", "candidate_vto_copy_22"),
   ("candidate_vto_copy_17", "candidate_vto_copy_21"),
   ("candidate_vto_copy_18", "candidate_vto_copy_16"),
   ("candidate_vto_copy_19", "candidate_vto_copy_17"),
   ("candidate_vto_copy_20", "candidate_vto_copy_18"),
   ("candidate_vto_copy_21", "candidate_vto_copy_19"),
   ("candidate_vto_copy_22", "candidate_vto_copy_20"),
   ("candidate_vto_copy_31", "candidate_vto_copy_40"),
   ("candidate_vto_copy_32", "candidate_vto_copy_36"),
   ("candidate_vto_copy_34", "candidate_vto_copy_39"),
   ("candidate_vto_copy_35", "candidate_vto_copy_31"),
   ("candidate_vto_copy_36", "candidate_vto_copy_32"),
   ("candidate_vto_copy_39", "candidate_vto_copy_34"),
   ("candidate_vto_copy_40", "candidate_vto_copy_35")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map fun pair => (⟨pair.1⟩, ⟨pair.2⟩)

def names : Renaming :=
  ⟨RenamingTable.equivalence registers (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
abbrev limits := ExactPortBounds.bounds (IO.FP.io Word)
abbrev donorBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_2", "candidate_vadd_3",
   "candidate_vadd_4", "candidate_vadd_5", "candidate_vbmm_4", "candidate_vbmm_5",
   "candidate_vbmm_6", "candidate_vbmm_8", "candidate_vcat", "candidate_vcat_1",
   "candidate_vcat_5", "candidate_vcat_6", "candidate_vgt_2", "candidate_vgt_3",
   "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmean", "candidate_vmean_1",
   "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmm_8",
   "candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13",
   "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17",
   "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_22", "candidate_vmul_23",
   "candidate_vmul_5", "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1",
   "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsub",
   "candidate_vsub_1", "candidate_vsub_4", "candidate_vsub_5", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2",
   "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_3",
   "candidate_vto_copy_35", "candidate_vto_copy_36", "candidate_vto_copy_39", "candidate_vto_copy_4",
   "candidate_vto_copy_40", "candidate_vto_copy_6", "input0", "input1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource
