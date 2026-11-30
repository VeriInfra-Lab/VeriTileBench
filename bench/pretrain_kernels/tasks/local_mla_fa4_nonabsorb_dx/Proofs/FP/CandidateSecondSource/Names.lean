import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateSecondSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r84_col", "r87_col"),
   ("r84_group", "r87_group"),
   ("r84_lane", "r87_lane"),
   ("r84_left", "r87_left"),
   ("r84_right", "r87_right"),
   ("r84_row", "r87_row"),
   ("r84_value", "r87_value"),
   ("r85_col", "r88_col"),
   ("r85_group", "r88_group"),
   ("r85_lane", "r88_lane"),
   ("r85_left", "r88_left"),
   ("r85_right", "r88_right"),
   ("r85_row", "r88_row"),
   ("r85_value", "r88_value"),
   ("r86_value", "r89_value"),
   ("r86_z", "r89_z"),
   ("r87_col", "r84_col"),
   ("r87_dot_grad", "r90_dot_grad"),
   ("r87_group", "r84_group"),
   ("r87_lane", "r90_lane"),
   ("r87_left", "r84_left"),
   ("r87_right", "r84_right"),
   ("r87_row", "r84_row"),
   ("r87_row_grad", "r90_row_grad"),
   ("r87_row_values", "r90_row_values"),
   ("r87_value", "r90_value"),
   ("r87_weighted", "r90_weighted"),
   ("r87_z", "r90_z"),
   ("r88_col", "r85_col"),
   ("r88_group", "r85_group"),
   ("r88_lane", "r85_lane"),
   ("r88_left", "r85_left"),
   ("r88_right", "r85_right"),
   ("r88_row", "r85_row"),
   ("r88_value", "r91_value"),
   ("r88_z", "r91_z"),
   ("r89_value", "r92_value"),
   ("r89_z", "r92_z"),
   ("r90_col", "r93_col"),
   ("r90_dot_grad", "r87_dot_grad"),
   ("r90_group", "r93_group"),
   ("r90_lane", "r93_lane"),
   ("r90_left", "r93_left"),
   ("r90_right", "r93_right"),
   ("r90_row", "r93_row"),
   ("r90_row_grad", "r87_row_grad"),
   ("r90_row_values", "r87_row_values"),
   ("r90_value", "r93_value"),
   ("r90_weighted", "r87_weighted"),
   ("r90_z", "r87_z"),
   ("r91_value", "r95_value"),
   ("r91_z", "r95_z"),
   ("r92_value", "r96_value"),
   ("r92_z", "r96_z"),
   ("r93_col", "r90_col"),
   ("r93_group", "r90_group"),
   ("r93_lane", "r84_lane"),
   ("r93_left", "r90_left"),
   ("r93_right", "r90_right"),
   ("r93_row", "r90_row"),
   ("r93_value", "r97_value"),
   ("r93_z", "r97_z"),
   ("r94_value", "r98_value"),
   ("r94_z", "r98_z"),
   ("r95_value", "r99_value"),
   ("r95_z", "r99_z"),
   ("r96_value", "r86_value"),
   ("r96_z", "r86_z"),
   ("r97_value", "r84_value"),
   ("r97_z", "r93_z"),
   ("r98_value", "r94_value"),
   ("r98_z", "r94_z"),
   ("r99_value", "r85_value"),
   ("r99_z", "r88_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_10", "candidate_vbmm_11"),
   ("candidate_vbmm_11", "candidate_vbmm_12"),
   ("candidate_vbmm_12", "candidate_vbmm_9"),
   ("candidate_vbmm_9", "candidate_vbmm_10"),
   ("candidate_vslice_backward_2", "candidate_vslice_backward_3"),
   ("candidate_vslice_backward_3", "candidate_vslice_backward_4"),
   ("candidate_vslice_backward_4", "candidate_vslice_backward_2"),
   ("candidate_vto_copy_20", "candidate_vto_copy_21"),
   ("candidate_vto_copy_21", "candidate_vto_copy_20"),
   ("candidate_vto_copy_22", "candidate_vto_copy_23"),
   ("candidate_vto_copy_23", "candidate_vto_copy_22")]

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
  ["candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm_1", "candidate_vbmm_10",
   "candidate_vbmm_11", "candidate_vbmm_9", "candidate_vgt", "candidate_vmasked_fill_5",
   "candidate_vmm_4", "candidate_vmul_22", "candidate_vslice_backward", "candidate_vslice_backward_1",
   "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vsoftmax", "candidate_vsoftmax_backward_data_1",
   "candidate_vto_copy_21", "candidate_vto_copy_23", "candidate_vto_copy_29", "candidate_vto_copy_30"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateSecondSource
