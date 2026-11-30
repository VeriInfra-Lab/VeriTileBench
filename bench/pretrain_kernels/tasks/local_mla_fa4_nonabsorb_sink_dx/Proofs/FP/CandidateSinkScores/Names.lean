import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r16_col", "r18_col"),
   ("r16_lane", "r18_lane"),
   ("r16_left", "r18_left"),
   ("r16_right", "r18_right"),
   ("r16_row", "r18_row"),
   ("r16_value", "r18_value"),
   ("r17_value", "r19_value"),
   ("r17_z", "r19_z"),
   ("r18_col", "r16_col"),
   ("r18_lane", "r16_lane"),
   ("r18_left", "r16_left"),
   ("r18_right", "r16_right"),
   ("r18_row", "r16_row"),
   ("r18_value", "r20_value"),
   ("r18_z", "r20_z"),
   ("r19_lane", "r21_lane"),
   ("r19_value", "r21_value"),
   ("r19_z", "r21_z"),
   ("r20_value", "r22_value"),
   ("r20_z", "r22_z"),
   ("r21_lane", "r19_lane"),
   ("r21_value", "r23_value"),
   ("r21_z", "r23_z"),
   ("r22_value", "r24_value"),
   ("r22_z", "r24_z"),
   ("r23_value", "r25_value"),
   ("r23_z", "r25_z"),
   ("r24_value", "r26_value"),
   ("r24_z", "r26_z"),
   ("r25_col", "r27_col"),
   ("r25_lane", "r27_lane"),
   ("r25_left", "r27_left"),
   ("r25_right", "r27_right"),
   ("r25_row", "r27_row"),
   ("r25_value", "r27_value"),
   ("r25_z", "r17_z"),
   ("r26_col", "r28_col"),
   ("r26_lane", "r28_lane"),
   ("r26_left", "r28_left"),
   ("r26_right", "r28_right"),
   ("r26_row", "r28_row"),
   ("r26_value", "r28_value"),
   ("r26_z", "r18_z"),
   ("r27_col", "r25_col"),
   ("r27_lane", "r25_lane"),
   ("r27_left", "r25_left"),
   ("r27_right", "r25_right"),
   ("r27_row", "r25_row"),
   ("r27_value", "r29_value"),
   ("r27_z", "r29_z"),
   ("r28_col", "r26_col"),
   ("r28_lane", "r26_lane"),
   ("r28_left", "r26_left"),
   ("r28_right", "r26_right"),
   ("r28_row", "r26_row"),
   ("r28_value", "r30_value"),
   ("r28_z", "r30_z"),
   ("r29_lane", "r31_lane"),
   ("r29_value", "r31_value"),
   ("r29_z", "r31_z"),
   ("r30_value", "r32_value"),
   ("r30_z", "r32_z"),
   ("r31_lane", "r29_lane"),
   ("r31_value", "r33_value"),
   ("r31_z", "r33_z"),
   ("r32_value", "r34_value"),
   ("r32_z", "r34_z"),
   ("r33_value", "r35_value"),
   ("r33_z", "r35_z"),
   ("r34_value", "r36_value"),
   ("r34_z", "r36_z"),
   ("r35_value", "r37_value"),
   ("r35_z", "r37_z"),
   ("r36_value", "r38_value"),
   ("r36_z", "r38_z"),
   ("r37_value", "r39_value"),
   ("r37_z", "r39_z"),
   ("r38_value", "r40_value"),
   ("r38_z", "r40_z"),
   ("r39_value", "r41_value"),
   ("r39_z", "r41_z"),
   ("r40_value", "r42_value"),
   ("r40_z", "r42_z"),
   ("r41_value", "r43_value"),
   ("r41_z", "r43_z"),
   ("r42_value", "r44_value"),
   ("r42_z", "r44_z"),
   ("r43_value", "r45_value"),
   ("r43_z", "r45_z"),
   ("r44_value", "r46_value"),
   ("r44_z", "r46_z"),
   ("r45_value", "r47_value"),
   ("r45_z", "r47_z"),
   ("r46_value", "r48_value"),
   ("r46_z", "r48_z"),
   ("r47_value", "r49_value"),
   ("r47_z", "r49_z"),
   ("r48_value", "r50_value"),
   ("r48_z", "r50_z"),
   ("r49_col", "r51_col"),
   ("r49_group", "r51_group"),
   ("r49_lane", "r51_lane"),
   ("r49_left", "r51_left"),
   ("r49_right", "r51_right"),
   ("r49_row", "r51_row"),
   ("r49_value", "r51_value"),
   ("r49_z", "r27_z"),
   ("r50_col", "r52_col"),
   ("r50_group", "r52_group"),
   ("r50_lane", "r52_lane"),
   ("r50_left", "r52_left"),
   ("r50_right", "r52_right"),
   ("r50_row", "r52_row"),
   ("r50_value", "r52_value"),
   ("r50_z", "r28_z"),
   ("r51_col", "r49_col"),
   ("r51_group", "r49_group"),
   ("r51_lane", "r49_lane"),
   ("r51_left", "r49_left"),
   ("r51_right", "r49_right"),
   ("r51_row", "r49_row"),
   ("r51_value", "r53_value"),
   ("r51_z", "r53_z"),
   ("r52_col", "r50_col"),
   ("r52_group", "r50_group"),
   ("r52_lane", "r50_lane"),
   ("r52_left", "r50_left"),
   ("r52_right", "r50_right"),
   ("r52_row", "r50_row"),
   ("r52_value", "r54_value"),
   ("r52_z", "r54_z"),
   ("r53_value", "r55_value"),
   ("r53_z", "r55_z"),
   ("r54_value", "r56_value"),
   ("r54_z", "r56_z"),
   ("r55_col", "r57_col"),
   ("r55_group", "r57_group"),
   ("r55_lane", "r57_lane"),
   ("r55_left", "r57_left"),
   ("r55_right", "r57_right"),
   ("r55_row", "r57_row"),
   ("r55_value", "r57_value"),
   ("r55_z", "r51_z"),
   ("r56_value", "r58_value"),
   ("r56_z", "r58_z"),
   ("r57_col", "r55_col"),
   ("r57_group", "r55_group"),
   ("r57_lane", "r55_lane"),
   ("r57_left", "r55_left"),
   ("r57_right", "r55_right"),
   ("r57_row", "r55_row"),
   ("r57_value", "r59_value"),
   ("r57_z", "r59_z"),
   ("r58_value", "r60_value"),
   ("r58_z", "r60_z"),
   ("r59_value", "r61_value"),
   ("r59_z", "r61_z"),
   ("r60_value", "r62_value"),
   ("r60_z", "r62_z"),
   ("r61_value", "r17_value"),
   ("r61_z", "r57_z"),
   ("r62_value", "r16_value"),
   ("r62_z", "r52_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vmul_10", "candidate_vmul_11"),
   ("candidate_vmul_11", "candidate_vmul_12"),
   ("candidate_vmul_12", "candidate_vmul_13"),
   ("candidate_vmul_13", "candidate_vmul_14"),
   ("candidate_vmul_14", "candidate_vmul_15"),
   ("candidate_vmul_15", "candidate_vmul_16"),
   ("candidate_vmul_16", "candidate_vmul_17"),
   ("candidate_vmul_17", "candidate_vmul_18"),
   ("candidate_vmul_18", "candidate_vmul_19"),
   ("candidate_vmul_19", "candidate_vmul_20"),
   ("candidate_vmul_20", "candidate_vmul_7"),
   ("candidate_vmul_7", "candidate_vmul_8"),
   ("candidate_vmul_8", "candidate_vmul_9"),
   ("candidate_vmul_9", "candidate_vmul_10"),
   ("candidate_vto_copy_16", "candidate_vto_copy_5"),
   ("candidate_vto_copy_17", "candidate_vto_copy_18"),
   ("candidate_vto_copy_18", "candidate_vto_copy_19"),
   ("candidate_vto_copy_19", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_21"),
   ("candidate_vto_copy_21", "candidate_vto_copy_22"),
   ("candidate_vto_copy_22", "candidate_vto_copy_23"),
   ("candidate_vto_copy_23", "candidate_vto_copy_17"),
   ("candidate_vto_copy_5", "candidate_vto_copy_16")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_nonabsorb_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_wgrad.WitnessInput.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4", "candidate_vadd_5",
   "candidate_vadd_6", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2",
   "candidate_vcat", "candidate_vcat_1", "candidate_vcat_2", "candidate_vcat_3",
   "candidate_vgt", "candidate_vmasked_fill_2", "candidate_vmean", "candidate_vmean_1",
   "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul_10",
   "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14",
   "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18",
   "candidate_vmul_19", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9",
   "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vsub", "candidate_vsub_1", "candidate_vsub_2", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_16", "candidate_vto_copy_17", "candidate_vto_copy_18",
   "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21",
   "candidate_vto_copy_22", "candidate_vto_copy_3", "candidate_vto_copy_4", "input0"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

attribute [local irreducible] relabel in
theorem transfer (M : Algebra Word) (a b : List ComputeStmt) (s t : State Word)
    (binding : ProgramCorrespondence names a b)
    (caps : Transfers M former (sourceBounds names limits) a)
    (old : Trace M former a (relabel names.symm s) t) :
    Trace M limits b s (relabel names t) :=
  binding.transfer_trace M limits s t old.ran
    (trace M former (sourceBounds names limits) a caps _ old.safe)

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkScores
