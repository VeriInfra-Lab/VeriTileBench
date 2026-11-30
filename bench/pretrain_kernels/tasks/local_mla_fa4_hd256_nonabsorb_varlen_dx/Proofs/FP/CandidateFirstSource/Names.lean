import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateFirstSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r119_col", "r126_col"),
   ("r119_group", "r126_group"),
   ("r119_lane", "r126_lane"),
   ("r119_left", "r126_left"),
   ("r119_right", "r126_right"),
   ("r119_row", "r126_row"),
   ("r119_value", "r126_value"),
   ("r120_col", "r127_col"),
   ("r120_group", "r127_group"),
   ("r120_lane", "r127_lane"),
   ("r120_left", "r127_left"),
   ("r120_right", "r127_right"),
   ("r120_row", "r127_row"),
   ("r120_value", "r127_value"),
   ("r121_value", "r128_value"),
   ("r121_z", "r128_z"),
   ("r122_dot_grad", "r129_dot_grad"),
   ("r122_lane", "r129_lane"),
   ("r122_row_grad", "r129_row_grad"),
   ("r122_row_values", "r129_row_values"),
   ("r122_value", "r129_value"),
   ("r122_weighted", "r129_weighted"),
   ("r122_z", "r129_z"),
   ("r123_value", "r130_value"),
   ("r123_z", "r130_z"),
   ("r124_value", "r131_value"),
   ("r124_z", "r131_z"),
   ("r125_col", "r132_col"),
   ("r125_group", "r132_group"),
   ("r125_lane", "r132_lane"),
   ("r125_left", "r132_left"),
   ("r125_right", "r132_right"),
   ("r125_row", "r132_row"),
   ("r125_value", "r132_value"),
   ("r126_col", "r119_col"),
   ("r126_group", "r119_group"),
   ("r126_lane", "r119_lane"),
   ("r126_left", "r119_left"),
   ("r126_right", "r119_right"),
   ("r126_row", "r119_row"),
   ("r126_value", "r119_value"),
   ("r127_col", "r120_col"),
   ("r127_group", "r120_group"),
   ("r127_lane", "r120_lane"),
   ("r127_left", "r120_left"),
   ("r127_right", "r120_right"),
   ("r127_row", "r120_row"),
   ("r127_value", "r120_value"),
   ("r128_value", "r121_value"),
   ("r128_z", "r121_z"),
   ("r129_dot_grad", "r122_dot_grad"),
   ("r129_lane", "r122_lane"),
   ("r129_row_grad", "r122_row_grad"),
   ("r129_row_values", "r122_row_values"),
   ("r129_value", "r122_value"),
   ("r129_weighted", "r122_weighted"),
   ("r129_z", "r122_z"),
   ("r130_value", "r123_value"),
   ("r130_z", "r123_z"),
   ("r131_value", "r124_value"),
   ("r131_z", "r124_z"),
   ("r132_col", "r125_col"),
   ("r132_group", "r125_group"),
   ("r132_lane", "r125_lane"),
   ("r132_left", "r125_left"),
   ("r132_right", "r125_right"),
   ("r132_row", "r125_row"),
   ("r132_value", "r125_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_14", "candidate_vbmm_16"),
   ("candidate_vbmm_15", "candidate_vbmm_17"),
   ("candidate_vbmm_16", "candidate_vbmm_18"),
   ("candidate_vbmm_17", "candidate_vbmm_15"),
   ("candidate_vbmm_18", "candidate_vbmm_14"),
   ("candidate_vto_copy_22", "candidate_vto_copy_23"),
   ("candidate_vto_copy_23", "candidate_vto_copy_22"),
   ("candidate_vto_copy_24", "candidate_vto_copy_25"),
   ("candidate_vto_copy_25", "candidate_vto_copy_24"),
   ("candidate_vto_copy_36", "candidate_vto_copy_37"),
   ("candidate_vto_copy_37", "candidate_vto_copy_36")]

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
  ["candidate_vbmm_1", "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vbmm_16",
   "candidate_vgt", "candidate_vmasked_fill_5", "candidate_vmm_4", "candidate_vmul_26",
   "candidate_vsoftmax", "candidate_vsoftmax_backward_data_2", "candidate_vto_copy_23", "candidate_vto_copy_25",
   "candidate_vto_copy_36"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateFirstSource
