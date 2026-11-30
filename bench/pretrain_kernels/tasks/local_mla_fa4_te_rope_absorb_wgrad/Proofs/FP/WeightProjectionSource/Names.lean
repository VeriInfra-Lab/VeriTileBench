import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r14_value", "r31_value"),
   ("r14_z", "r31_z"),
   ("r15_value", "r14_value"),
   ("r15_z", "r14_z"),
   ("r16_value", "r29_value"),
   ("r16_z", "r29_z"),
   ("r17_value", "r30_value"),
   ("r17_z", "r30_z"),
   ("r18_col", "r32_col"),
   ("r18_lane", "r32_lane"),
   ("r18_left", "r32_left"),
   ("r18_right", "r32_right"),
   ("r18_row", "r32_row"),
   ("r18_value", "r32_value"),
   ("r19_value", "r33_value"),
   ("r19_z", "r33_z"),
   ("r20_value", "r34_value"),
   ("r20_z", "r34_z"),
   ("r21_lane", "r35_lane"),
   ("r21_value", "r35_value"),
   ("r21_z", "r35_z"),
   ("r22_value", "r36_value"),
   ("r22_z", "r36_z"),
   ("r23_value", "r37_value"),
   ("r23_z", "r37_z"),
   ("r24_value", "r38_value"),
   ("r24_z", "r38_z"),
   ("r25_value", "r39_value"),
   ("r25_z", "r39_z"),
   ("r26_value", "r40_value"),
   ("r26_z", "r40_z"),
   ("r27_col", "r41_col"),
   ("r27_lane", "r41_lane"),
   ("r27_left", "r41_left"),
   ("r27_right", "r41_right"),
   ("r27_row", "r41_row"),
   ("r27_value", "r41_value"),
   ("r28_col", "r42_col"),
   ("r28_lane", "r42_lane"),
   ("r28_left", "r42_left"),
   ("r28_right", "r42_right"),
   ("r28_row", "r42_row"),
   ("r28_value", "r42_value"),
   ("r29_value", "r43_value"),
   ("r29_z", "r43_z"),
   ("r30_value", "r44_value"),
   ("r30_z", "r44_z"),
   ("r31_lane", "r45_lane"),
   ("r31_value", "r45_value"),
   ("r31_z", "r45_z"),
   ("r32_col", "r18_col"),
   ("r32_lane", "r18_lane"),
   ("r32_left", "r18_left"),
   ("r32_right", "r18_right"),
   ("r32_row", "r18_row"),
   ("r32_value", "r46_value"),
   ("r32_z", "r46_z"),
   ("r33_value", "r47_value"),
   ("r33_z", "r47_z"),
   ("r34_value", "r48_value"),
   ("r34_z", "r48_z"),
   ("r35_lane", "r21_lane"),
   ("r35_value", "r49_value"),
   ("r35_z", "r49_z"),
   ("r36_value", "r50_value"),
   ("r36_z", "r50_z"),
   ("r37_col", "r51_col"),
   ("r37_lane", "r51_lane"),
   ("r37_left", "r51_left"),
   ("r37_right", "r51_right"),
   ("r37_row", "r51_row"),
   ("r37_value", "r51_value"),
   ("r37_z", "r23_z"),
   ("r38_value", "r24_value"),
   ("r38_z", "r24_z"),
   ("r39_value", "r25_value"),
   ("r39_z", "r25_z"),
   ("r40_value", "r26_value"),
   ("r40_z", "r26_z"),
   ("r41_col", "r27_col"),
   ("r41_lane", "r27_lane"),
   ("r41_left", "r27_left"),
   ("r41_right", "r27_right"),
   ("r41_row", "r27_row"),
   ("r41_value", "r27_value"),
   ("r42_col", "r28_col"),
   ("r42_lane", "r28_lane"),
   ("r42_left", "r28_left"),
   ("r42_right", "r28_right"),
   ("r42_row", "r28_row"),
   ("r42_value", "r28_value"),
   ("r43_value", "r16_value"),
   ("r43_z", "r16_z"),
   ("r44_value", "r17_value"),
   ("r44_z", "r17_z"),
   ("r45_lane", "r31_lane"),
   ("r45_value", "r15_value"),
   ("r45_z", "r15_z"),
   ("r46_value", "r18_value"),
   ("r46_z", "r32_z"),
   ("r47_value", "r19_value"),
   ("r47_z", "r19_z"),
   ("r48_value", "r20_value"),
   ("r48_z", "r20_z"),
   ("r49_value", "r21_value"),
   ("r49_z", "r21_z"),
   ("r50_value", "r22_value"),
   ("r50_z", "r22_z"),
   ("r51_col", "r37_col"),
   ("r51_lane", "r37_lane"),
   ("r51_left", "r37_left"),
   ("r51_right", "r37_right"),
   ("r51_row", "r37_row"),
   ("r51_value", "r23_value")]

private def regionStrings : List (String × String) :=
  [("vmul_10", "vmul_16"),
   ("vmul_13", "vmul_7"),
   ("vmul_14", "vmul_8"),
   ("vmul_15", "vmul_9"),
   ("vmul_16", "vmul_10"),
   ("vmul_7", "vmul_13"),
   ("vmul_8", "vmul_14"),
   ("vmul_9", "vmul_15"),
   ("vpow_1", "vpow_3"),
   ("vpow_2", "vpow_4"),
   ("vpow_3", "vpow_1"),
   ("vpow_4", "vpow_2"),
   ("vto_copy_16", "vto_copy_21"),
   ("vto_copy_17", "vto_copy_22"),
   ("vto_copy_18", "vto_copy_23"),
   ("vto_copy_19", "vto_copy_24"),
   ("vto_copy_20", "vto_copy_5"),
   ("vto_copy_21", "vto_copy_16"),
   ("vto_copy_22", "vto_copy_17"),
   ("vto_copy_23", "vto_copy_18"),
   ("vto_copy_24", "vto_copy_19"),
   ("vto_copy_5", "vto_copy_20")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_fwd.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "parameter0", "parameter1", "parameter2",
   "parameter3", "parameter4", "parameter5", "parameter6",
   "vadd", "vadd_1", "vadd_2", "vadd_3",
   "vmasked_fill", "vmean", "vmean_1", "vmm",
   "vmm_1", "vmm_2", "vmm_3", "vmul",
   "vmul_1", "vmul_10", "vmul_2", "vmul_3",
   "vmul_4", "vmul_5", "vmul_6", "vmul_7",
   "vmul_8", "vmul_9", "vpow_1", "vpow_2",
   "vrsqrt", "vrsqrt_1", "vto_copy", "vto_copy_1",
   "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19",
   "vto_copy_2", "vto_copy_3", "vto_copy_4", "vto_copy_5",
   "vto_copy_6", "vtriu"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightProjectionSource
