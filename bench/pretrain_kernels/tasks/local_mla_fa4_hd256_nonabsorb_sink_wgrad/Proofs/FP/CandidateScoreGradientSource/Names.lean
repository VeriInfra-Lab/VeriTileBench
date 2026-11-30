import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateScoreGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r78_col", "r81_col"),
   ("r78_group", "r81_group"),
   ("r78_lane", "r81_lane"),
   ("r78_left", "r81_left"),
   ("r78_right", "r81_right"),
   ("r78_row", "r81_row"),
   ("r78_value", "r81_value"),
   ("r79_value", "r82_value"),
   ("r79_z", "r82_z"),
   ("r80_value", "r83_value"),
   ("r80_z", "r83_z"),
   ("r81_col", "r78_col"),
   ("r81_dot_grad", "r84_dot_grad"),
   ("r81_group", "r78_group"),
   ("r81_lane", "r84_lane"),
   ("r81_left", "r78_left"),
   ("r81_right", "r78_right"),
   ("r81_row", "r78_row"),
   ("r81_row_grad", "r84_row_grad"),
   ("r81_row_values", "r84_row_values"),
   ("r81_value", "r84_value"),
   ("r81_weighted", "r84_weighted"),
   ("r81_z", "r84_z"),
   ("r82_value", "r79_value"),
   ("r82_z", "r79_z"),
   ("r83_value", "r80_value"),
   ("r83_z", "r80_z"),
   ("r84_col", "r92_col"),
   ("r84_dot_grad", "r81_dot_grad"),
   ("r84_group", "r92_group"),
   ("r84_lane", "r92_lane"),
   ("r84_left", "r92_left"),
   ("r84_right", "r92_right"),
   ("r84_row", "r92_row"),
   ("r84_row_grad", "r81_row_grad"),
   ("r84_row_values", "r81_row_values"),
   ("r84_value", "r92_value"),
   ("r84_weighted", "r81_weighted"),
   ("r84_z", "r81_z"),
   ("r85_value", "r93_value"),
   ("r85_z", "r93_z"),
   ("r86_value", "r94_value"),
   ("r86_z", "r94_z"),
   ("r87_dot_grad", "r95_dot_grad"),
   ("r87_lane", "r95_lane"),
   ("r87_row_grad", "r95_row_grad"),
   ("r87_row_values", "r95_row_values"),
   ("r87_value", "r95_value"),
   ("r87_weighted", "r95_weighted"),
   ("r87_z", "r95_z"),
   ("r92_col", "r84_col"),
   ("r92_group", "r84_group"),
   ("r92_lane", "r78_lane"),
   ("r92_left", "r84_left"),
   ("r92_right", "r84_right"),
   ("r92_row", "r84_row"),
   ("r92_value", "r78_value"),
   ("r93_value", "r85_value"),
   ("r93_z", "r85_z"),
   ("r94_value", "r86_value"),
   ("r94_z", "r86_z"),
   ("r95_dot_grad", "r87_dot_grad"),
   ("r95_lane", "r87_lane"),
   ("r95_row_grad", "r87_row_grad"),
   ("r95_row_values", "r87_row_values"),
   ("r95_value", "r87_value"),
   ("r95_weighted", "r87_weighted"),
   ("r95_z", "r87_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_10", "candidate_vbmm_6"),
   ("candidate_vbmm_6", "candidate_vbmm_7"),
   ("candidate_vbmm_7", "candidate_vbmm_10"),
   ("candidate_vslice_backward_1", "candidate_vslice_backward_3"),
   ("candidate_vslice_backward_3", "candidate_vslice_backward_1")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vmm_4",
   "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vsoftmax", "candidate_vsoftmax_1",
   "candidate_vsoftmax_backward_data", "candidate_vsoftmax_backward_data_1", "candidate_vto_copy_31", "candidate_vto_copy_33"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateScoreGradientSource
