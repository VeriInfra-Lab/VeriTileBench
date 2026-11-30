import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r14_value", "r28_value"),
   ("r14_z", "r28_z"),
   ("r15_value", "r14_value"),
   ("r15_z", "r14_z"),
   ("r16_value", "r15_value"),
   ("r16_z", "r15_z"),
   ("r17_value", "r16_value"),
   ("r17_z", "r16_z"),
   ("r18_value", "r17_value"),
   ("r18_z", "r17_z"),
   ("r19_value", "r18_value"),
   ("r19_z", "r18_z"),
   ("r20_value", "r19_value"),
   ("r20_z", "r19_z"),
   ("r21_value", "r20_value"),
   ("r21_z", "r20_z"),
   ("r22_value", "r21_value"),
   ("r22_z", "r21_z"),
   ("r23_value", "r22_value"),
   ("r23_z", "r22_z"),
   ("r24_value", "r23_value"),
   ("r24_z", "r23_z"),
   ("r25_value", "r24_value"),
   ("r25_z", "r24_z"),
   ("r26_value", "r25_value"),
   ("r26_z", "r25_z"),
   ("r27_value", "r26_value"),
   ("r27_z", "r26_z"),
   ("r28_value", "r27_value"),
   ("r28_z", "r27_z"),
   ("r76_value", "r96_value"),
   ("r76_z", "r78_z"),
   ("r77_value", "r76_value"),
   ("r77_z", "r76_z"),
   ("r78_col", "r79_col"),
   ("r78_group", "r79_group"),
   ("r78_lane", "r79_lane"),
   ("r78_left", "r79_left"),
   ("r78_right", "r79_right"),
   ("r78_row", "r79_row"),
   ("r78_value", "r77_value"),
   ("r78_z", "r77_z"),
   ("r79_col", "r78_col"),
   ("r79_group", "r78_group"),
   ("r79_lane", "r78_lane"),
   ("r79_left", "r78_left"),
   ("r79_right", "r78_right"),
   ("r79_row", "r78_row"),
   ("r79_value", "r78_value"),
   ("r79_z", "r88_z"),
   ("r80_value", "r79_value"),
   ("r80_z", "r79_z"),
   ("r81_value", "r80_value"),
   ("r81_z", "r80_z"),
   ("r82_value", "r81_value"),
   ("r82_z", "r81_z"),
   ("r83_value", "r82_value"),
   ("r83_z", "r82_z"),
   ("r84_lane", "r85_lane"),
   ("r84_maximum", "r85_maximum"),
   ("r84_row_values", "r85_row_values"),
   ("r84_total", "r85_total"),
   ("r84_value", "r83_value"),
   ("r84_weights", "r85_weights"),
   ("r84_z", "r83_z"),
   ("r85_lane", "r84_lane"),
   ("r85_maximum", "r84_maximum"),
   ("r85_row_values", "r84_row_values"),
   ("r85_total", "r84_total"),
   ("r85_value", "r84_value"),
   ("r85_weights", "r84_weights"),
   ("r85_z", "r84_z"),
   ("r86_value", "r85_value"),
   ("r86_z", "r85_z"),
   ("r87_value", "r97_value"),
   ("r87_z", "r97_z"),
   ("r88_col", "r90_col"),
   ("r88_group", "r90_group"),
   ("r88_lane", "r90_lane"),
   ("r88_left", "r90_left"),
   ("r88_right", "r90_right"),
   ("r88_row", "r90_row"),
   ("r88_value", "r86_value"),
   ("r88_z", "r86_z"),
   ("r89_value", "r87_value"),
   ("r89_z", "r87_z"),
   ("r90_col", "r88_col"),
   ("r90_group", "r88_group"),
   ("r90_lane", "r88_lane"),
   ("r90_left", "r88_left"),
   ("r90_right", "r88_right"),
   ("r90_row", "r88_row"),
   ("r90_value", "r88_value"),
   ("r90_z", "r96_z"),
   ("r91_value", "r89_value"),
   ("r91_z", "r89_z"),
   ("r92_value", "r90_value"),
   ("r92_z", "r90_z"),
   ("r93_value", "r91_value"),
   ("r93_z", "r91_z"),
   ("r94_lane", "r96_lane"),
   ("r94_maximum", "r96_maximum"),
   ("r94_row_values", "r96_row_values"),
   ("r94_total", "r96_total"),
   ("r94_value", "r92_value"),
   ("r94_weights", "r96_weights"),
   ("r94_z", "r92_z"),
   ("r95_value", "r93_value"),
   ("r95_z", "r93_z"),
   ("r96_lane", "r94_lane"),
   ("r96_maximum", "r94_maximum"),
   ("r96_row_values", "r94_row_values"),
   ("r96_total", "r94_total"),
   ("r96_value", "r94_value"),
   ("r96_weights", "r94_weights"),
   ("r96_z", "r94_z"),
   ("r97_value", "r95_value"),
   ("r97_z", "r95_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vto_copy_18", "candidate_vto_copy_19"),
   ("candidate_vto_copy_19", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_21"),
   ("candidate_vto_copy_21", "candidate_vto_copy_22"),
   ("candidate_vto_copy_22", "candidate_vto_copy_23"),
   ("candidate_vto_copy_23", "candidate_vto_copy_24"),
   ("candidate_vto_copy_24", "candidate_vto_copy_25"),
   ("candidate_vto_copy_25", "candidate_vto_copy_26"),
   ("candidate_vto_copy_26", "candidate_vto_copy_27"),
   ("candidate_vto_copy_27", "candidate_vto_copy_28"),
   ("candidate_vto_copy_28", "candidate_vto_copy_29"),
   ("candidate_vto_copy_29", "candidate_vto_copy_30"),
   ("candidate_vto_copy_30", "candidate_vto_copy_31"),
   ("candidate_vto_copy_31", "candidate_vto_copy_5"),
   ("candidate_vto_copy_5", "candidate_vto_copy_18")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_varlen_fwd.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3",
   "candidate_vadd_4", "candidate_vadd_5", "candidate_vadd_6", "candidate_vadd_7",
   "candidate_vadd_8", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2",
   "candidate_vbmm_4", "candidate_vbmm_6", "candidate_vcat", "candidate_vcat_1",
   "candidate_vcat_4", "candidate_vcat_5", "candidate_vcat_6", "candidate_vcat_7",
   "candidate_vcos", "candidate_vdiv", "candidate_vgt", "candidate_vgt_1",
   "candidate_vgt_2", "candidate_vindex", "candidate_vindex_1", "candidate_vmasked_fill",
   "candidate_vmasked_fill_1", "candidate_vmasked_fill_2", "candidate_vmean", "candidate_vmean_1",
   "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul",
   "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12",
   "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16",
   "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_2",
   "candidate_vmul_20", "candidate_vmul_21", "candidate_vmul_22", "candidate_vmul_23",
   "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vmul_6",
   "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1",
   "candidate_vpow_2", "candidate_vpow_3", "candidate_vreciprocal", "candidate_vrsqrt",
   "candidate_vrsqrt_1", "candidate_vsin", "candidate_vsoftmax", "candidate_vsoftmax_1",
   "candidate_vsoftmax_2", "candidate_vsub_4", "candidate_vsub_5", "candidate_vsub_6",
   "candidate_vsub_7", "candidate_vsub_8", "candidate_vto_copy", "candidate_vto_copy_1",
   "candidate_vto_copy_14", "candidate_vto_copy_15", "candidate_vto_copy_18", "candidate_vto_copy_19",
   "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22",
   "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26",
   "candidate_vto_copy_27", "candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_3",
   "candidate_vto_copy_30", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6",
   "input0", "parameter0", "parameter1", "parameter2",
   "parameter3", "parameter4", "parameter5", "parameter6"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateForwardSource
