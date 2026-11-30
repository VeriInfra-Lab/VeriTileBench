import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r65_value", "r66_value"),
   ("r65_z", "r66_z"),
   ("r66_value", "r67_value"),
   ("r66_z", "r67_z"),
   ("r67_col", "r68_col"),
   ("r67_group", "r68_group"),
   ("r67_lane", "r68_lane"),
   ("r67_left", "r68_left"),
   ("r67_right", "r68_right"),
   ("r67_row", "r68_row"),
   ("r67_value", "r68_value"),
   ("r67_z", "r65_z"),
   ("r68_col", "r67_col"),
   ("r68_group", "r67_group"),
   ("r68_lane", "r67_lane"),
   ("r68_left", "r67_left"),
   ("r68_right", "r67_right"),
   ("r68_row", "r67_row"),
   ("r68_value", "r69_value"),
   ("r68_z", "r69_z"),
   ("r69_value", "r70_value"),
   ("r69_z", "r70_z"),
   ("r70_col", "r71_col"),
   ("r70_lane", "r71_lane"),
   ("r70_left", "r71_left"),
   ("r70_right", "r71_right"),
   ("r70_row", "r71_row"),
   ("r70_value", "r71_value"),
   ("r70_z", "r68_z"),
   ("r71_col", "r70_col"),
   ("r71_lane", "r70_lane"),
   ("r71_left", "r70_left"),
   ("r71_right", "r70_right"),
   ("r71_row", "r70_row"),
   ("r71_value", "r72_value"),
   ("r71_z", "r72_z"),
   ("r72_value", "r73_value"),
   ("r72_z", "r73_z"),
   ("r73_value", "r74_value"),
   ("r73_z", "r74_z"),
   ("r74_value", "r75_value"),
   ("r74_z", "r75_z"),
   ("r75_value", "r76_value"),
   ("r75_z", "r76_z"),
   ("r76_value", "r77_value"),
   ("r76_z", "r77_z"),
   ("r77_lane", "r78_lane"),
   ("r77_maximum", "r78_maximum"),
   ("r77_row_values", "r78_row_values"),
   ("r77_total", "r78_total"),
   ("r77_value", "r78_value"),
   ("r77_weights", "r78_weights"),
   ("r77_z", "r78_z"),
   ("r78_lane", "r77_lane"),
   ("r78_maximum", "r77_maximum"),
   ("r78_row_values", "r77_row_values"),
   ("r78_total", "r77_total"),
   ("r78_value", "r79_value"),
   ("r78_weights", "r77_weights"),
   ("r78_z", "r79_z"),
   ("r79_col", "r80_col"),
   ("r79_lane", "r80_lane"),
   ("r79_left", "r80_left"),
   ("r79_right", "r80_right"),
   ("r79_row", "r80_row"),
   ("r79_value", "r80_value"),
   ("r79_z", "r71_z"),
   ("r80_col", "r79_col"),
   ("r80_lane", "r79_lane"),
   ("r80_left", "r79_left"),
   ("r80_right", "r79_right"),
   ("r80_row", "r79_row"),
   ("r80_value", "r82_value"),
   ("r80_z", "r82_z"),
   ("r81_col", "r84_col"),
   ("r81_group", "r84_group"),
   ("r81_lane", "r84_lane"),
   ("r81_left", "r84_left"),
   ("r81_right", "r84_right"),
   ("r81_row", "r84_row"),
   ("r81_value", "r84_value"),
   ("r82_value", "r65_value"),
   ("r82_z", "r80_z"),
   ("r84_col", "r81_col"),
   ("r84_group", "r81_group"),
   ("r84_lane", "r81_lane"),
   ("r84_left", "r81_left"),
   ("r84_right", "r81_right"),
   ("r84_row", "r81_row"),
   ("r84_value", "r81_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vto_copy_16", "candidate_vto_copy_5"),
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
   ("candidate_vto_copy_30", "candidate_vto_copy_19"),
   ("candidate_vto_copy_5", "candidate_vto_copy_16")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_fwd.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9",
   "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vbmm_3",
   "candidate_vcat", "candidate_vcat_1", "candidate_vcat_2", "candidate_vgt",
   "candidate_vgt_1", "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmm_1",
   "candidate_vmm_3", "candidate_vmm_4", "candidate_vmm_5", "candidate_vmm_6",
   "candidate_vmul_19", "candidate_vmul_20", "candidate_vsoftmax", "candidate_vsoftmax_1",
   "candidate_vsub_2", "candidate_vsub_3", "candidate_vto_copy_19", "candidate_vto_copy_20",
   "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24",
   "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28",
   "candidate_vto_copy_29", "candidate_vto_copy_5"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateForwardSource
