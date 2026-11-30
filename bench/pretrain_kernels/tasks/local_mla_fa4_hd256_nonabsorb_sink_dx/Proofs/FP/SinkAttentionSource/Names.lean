import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.SinkAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r91_value"),
   ("r100_z", "r94_z"),
   ("r101_col", "r98_col"),
   ("r101_group", "r98_group"),
   ("r101_lane", "r92_lane"),
   ("r101_left", "r98_left"),
   ("r101_right", "r98_right"),
   ("r101_row", "r98_row"),
   ("r101_value", "r92_value"),
   ("r91_col", "r94_col"),
   ("r91_group", "r94_group"),
   ("r91_lane", "r94_lane"),
   ("r91_left", "r94_left"),
   ("r91_right", "r94_right"),
   ("r91_row", "r94_row"),
   ("r91_value", "r94_value"),
   ("r92_col", "r95_col"),
   ("r92_group", "r95_group"),
   ("r92_lane", "r95_lane"),
   ("r92_left", "r95_left"),
   ("r92_right", "r95_right"),
   ("r92_row", "r95_row"),
   ("r92_value", "r95_value"),
   ("r93_value", "r96_value"),
   ("r93_z", "r96_z"),
   ("r94_col", "r91_col"),
   ("r94_group", "r91_group"),
   ("r94_lane", "r91_lane"),
   ("r94_left", "r91_left"),
   ("r94_right", "r91_right"),
   ("r94_row", "r91_row"),
   ("r94_value", "r97_value"),
   ("r94_z", "r97_z"),
   ("r95_col", "r92_col"),
   ("r95_dot_grad", "r98_dot_grad"),
   ("r95_group", "r92_group"),
   ("r95_lane", "r98_lane"),
   ("r95_left", "r92_left"),
   ("r95_right", "r92_right"),
   ("r95_row", "r92_row"),
   ("r95_row_grad", "r98_row_grad"),
   ("r95_row_values", "r98_row_values"),
   ("r95_value", "r98_value"),
   ("r95_weighted", "r98_weighted"),
   ("r95_z", "r98_z"),
   ("r96_value", "r99_value"),
   ("r96_z", "r99_z"),
   ("r97_value", "r100_value"),
   ("r97_z", "r100_z"),
   ("r98_col", "r101_col"),
   ("r98_dot_grad", "r95_dot_grad"),
   ("r98_group", "r101_group"),
   ("r98_lane", "r101_lane"),
   ("r98_left", "r101_left"),
   ("r98_right", "r101_right"),
   ("r98_row", "r101_row"),
   ("r98_row_grad", "r95_row_grad"),
   ("r98_row_values", "r95_row_values"),
   ("r98_value", "r101_value"),
   ("r98_weighted", "r95_weighted"),
   ("r98_z", "r95_z"),
   ("r99_value", "r93_value"),
   ("r99_z", "r93_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_10", "candidate_vbmm_11"),
   ("candidate_vbmm_11", "candidate_vbmm_12"),
   ("candidate_vbmm_12", "candidate_vbmm_9"),
   ("candidate_vbmm_9", "candidate_vbmm_10"),
   ("candidate_vslice_backward_3", "candidate_vslice_backward_4"),
   ("candidate_vslice_backward_4", "candidate_vslice_backward_3"),
   ("candidate_vto_copy_22", "candidate_vto_copy_23"),
   ("candidate_vto_copy_23", "candidate_vto_copy_22"),
   ("candidate_vto_copy_24", "candidate_vto_copy_31"),
   ("candidate_vto_copy_25", "candidate_vto_copy_24"),
   ("candidate_vto_copy_26", "candidate_vto_copy_25"),
   ("candidate_vto_copy_27", "candidate_vto_copy_26"),
   ("candidate_vto_copy_28", "candidate_vto_copy_27"),
   ("candidate_vto_copy_29", "candidate_vto_copy_28"),
   ("candidate_vto_copy_30", "candidate_vto_copy_29"),
   ("candidate_vto_copy_31", "candidate_vto_copy_30")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_sink_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_7", "candidate_vbmm_1", "candidate_vbmm_10", "candidate_vbmm_11",
   "candidate_vbmm_4", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8",
   "candidate_vbmm_9", "candidate_vcat_2", "candidate_vcat_3", "candidate_vcat_4",
   "candidate_vcat_5", "candidate_vgt", "candidate_vgt_1", "candidate_vmasked_fill_2",
   "candidate_vmasked_fill_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmm_4",
   "candidate_vmul_21", "candidate_vmul_22", "candidate_vmul_23", "candidate_vslice_backward",
   "candidate_vslice_backward_3", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsoftmax_backward_data",
   "candidate_vsoftmax_backward_data_1", "candidate_vsub_3", "candidate_vto_copy_14", "candidate_vto_copy_23",
   "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28",
   "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vto_copy_31", "candidate_vto_copy_33",
   "candidate_vto_copy_6", "input1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.SinkAttentionSource
