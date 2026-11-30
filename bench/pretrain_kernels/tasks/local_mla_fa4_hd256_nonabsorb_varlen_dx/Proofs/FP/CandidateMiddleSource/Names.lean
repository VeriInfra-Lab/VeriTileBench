import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateMiddleSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r107_col", "r110_col"),
   ("r107_group", "r110_group"),
   ("r107_lane", "r110_lane"),
   ("r107_left", "r110_left"),
   ("r107_right", "r110_right"),
   ("r107_row", "r110_row"),
   ("r107_value", "r110_value"),
   ("r108_col", "r111_col"),
   ("r108_group", "r111_group"),
   ("r108_lane", "r111_lane"),
   ("r108_left", "r111_left"),
   ("r108_right", "r111_right"),
   ("r108_row", "r111_row"),
   ("r108_value", "r111_value"),
   ("r109_value", "r112_value"),
   ("r109_z", "r112_z"),
   ("r110_col", "r107_col"),
   ("r110_dot_grad", "r113_dot_grad"),
   ("r110_group", "r107_group"),
   ("r110_lane", "r113_lane"),
   ("r110_left", "r107_left"),
   ("r110_right", "r107_right"),
   ("r110_row", "r107_row"),
   ("r110_row_grad", "r113_row_grad"),
   ("r110_row_values", "r113_row_values"),
   ("r110_value", "r113_value"),
   ("r110_weighted", "r113_weighted"),
   ("r110_z", "r113_z"),
   ("r111_col", "r108_col"),
   ("r111_group", "r108_group"),
   ("r111_lane", "r108_lane"),
   ("r111_left", "r108_left"),
   ("r111_right", "r108_right"),
   ("r111_row", "r108_row"),
   ("r111_value", "r114_value"),
   ("r111_z", "r114_z"),
   ("r112_value", "r115_value"),
   ("r112_z", "r115_z"),
   ("r113_col", "r116_col"),
   ("r113_dot_grad", "r110_dot_grad"),
   ("r113_group", "r116_group"),
   ("r113_lane", "r116_lane"),
   ("r113_left", "r116_left"),
   ("r113_right", "r116_right"),
   ("r113_row", "r116_row"),
   ("r113_row_grad", "r110_row_grad"),
   ("r113_row_values", "r110_row_values"),
   ("r113_value", "r116_value"),
   ("r113_weighted", "r110_weighted"),
   ("r113_z", "r110_z"),
   ("r114_value", "r108_value"),
   ("r114_z", "r111_z"),
   ("r115_value", "r109_value"),
   ("r115_z", "r109_z"),
   ("r116_col", "r113_col"),
   ("r116_group", "r113_group"),
   ("r116_lane", "r107_lane"),
   ("r116_left", "r113_left"),
   ("r116_right", "r113_right"),
   ("r116_row", "r113_row"),
   ("r116_value", "r107_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_11", "candidate_vbmm_12"),
   ("candidate_vbmm_12", "candidate_vbmm_13"),
   ("candidate_vbmm_13", "candidate_vbmm_14"),
   ("candidate_vbmm_14", "candidate_vbmm_11"),
   ("candidate_vto_copy_25", "candidate_vto_copy_26"),
   ("candidate_vto_copy_26", "candidate_vto_copy_25"),
   ("candidate_vto_copy_27", "candidate_vto_copy_28"),
   ("candidate_vto_copy_28", "candidate_vto_copy_27")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_varlen_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13",
   "candidate_vgt_1", "candidate_vmasked_fill_4", "candidate_vmm_4", "candidate_vmul_25",
   "candidate_vsoftmax_1", "candidate_vsoftmax_backward_data_1", "candidate_vto_copy_26", "candidate_vto_copy_28",
   "candidate_vto_copy_34"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateMiddleSource
