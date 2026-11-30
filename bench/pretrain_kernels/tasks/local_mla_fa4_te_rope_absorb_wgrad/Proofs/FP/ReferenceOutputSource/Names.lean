import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceOutputSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r59_value", "r73_value"),
   ("r59_z", "r73_z"),
   ("r60_col", "r74_col"),
   ("r60_lane", "r74_lane"),
   ("r60_left", "r74_left"),
   ("r60_right", "r74_right"),
   ("r60_row", "r74_row"),
   ("r60_value", "r74_value"),
   ("r61_col", "r75_col"),
   ("r61_group", "r75_group"),
   ("r61_lane", "r75_lane"),
   ("r61_left", "r75_left"),
   ("r61_right", "r75_right"),
   ("r61_row", "r75_row"),
   ("r61_value", "r75_value"),
   ("r62_col", "r76_col"),
   ("r62_group", "r76_group"),
   ("r62_lane", "r76_lane"),
   ("r62_left", "r76_left"),
   ("r62_right", "r76_right"),
   ("r62_row", "r76_row"),
   ("r62_value", "r76_value"),
   ("r63_value", "r77_value"),
   ("r63_z", "r77_z"),
   ("r64_dot_grad", "r78_dot_grad"),
   ("r64_lane", "r78_lane"),
   ("r64_row_grad", "r78_row_grad"),
   ("r64_row_values", "r78_row_values"),
   ("r64_value", "r78_value"),
   ("r64_weighted", "r78_weighted"),
   ("r64_z", "r78_z"),
   ("r65_value", "r79_value"),
   ("r65_z", "r79_z"),
   ("r66_value", "r80_value"),
   ("r66_z", "r80_z"),
   ("r67_col", "r81_col"),
   ("r67_group", "r81_group"),
   ("r67_lane", "r81_lane"),
   ("r67_left", "r81_left"),
   ("r67_right", "r81_right"),
   ("r67_row", "r81_row"),
   ("r67_value", "r81_value"),
   ("r68_value", "r82_value"),
   ("r68_z", "r82_z"),
   ("r69_col", "r83_col"),
   ("r69_lane", "r83_lane"),
   ("r69_left", "r83_left"),
   ("r69_right", "r83_right"),
   ("r69_row", "r83_row"),
   ("r69_value", "r83_value"),
   ("r73_value", "r59_value"),
   ("r73_z", "r59_z"),
   ("r74_col", "r60_col"),
   ("r74_lane", "r60_lane"),
   ("r74_left", "r60_left"),
   ("r74_right", "r60_right"),
   ("r74_row", "r60_row"),
   ("r74_value", "r60_value"),
   ("r75_col", "r61_col"),
   ("r75_group", "r61_group"),
   ("r75_lane", "r61_lane"),
   ("r75_left", "r61_left"),
   ("r75_right", "r61_right"),
   ("r75_row", "r61_row"),
   ("r75_value", "r61_value"),
   ("r76_col", "r62_col"),
   ("r76_group", "r62_group"),
   ("r76_lane", "r62_lane"),
   ("r76_left", "r62_left"),
   ("r76_right", "r62_right"),
   ("r76_row", "r62_row"),
   ("r76_value", "r62_value"),
   ("r77_value", "r63_value"),
   ("r77_z", "r63_z"),
   ("r78_dot_grad", "r64_dot_grad"),
   ("r78_lane", "r64_lane"),
   ("r78_row_grad", "r64_row_grad"),
   ("r78_row_values", "r64_row_values"),
   ("r78_value", "r64_value"),
   ("r78_weighted", "r64_weighted"),
   ("r78_z", "r64_z"),
   ("r79_value", "r65_value"),
   ("r79_z", "r65_z"),
   ("r80_value", "r66_value"),
   ("r80_z", "r66_z"),
   ("r81_col", "r67_col"),
   ("r81_group", "r67_group"),
   ("r81_lane", "r67_lane"),
   ("r81_left", "r67_left"),
   ("r81_right", "r67_right"),
   ("r81_row", "r67_row"),
   ("r81_value", "r67_value"),
   ("r82_value", "r68_value"),
   ("r82_z", "r68_z"),
   ("r83_col", "r69_col"),
   ("r83_lane", "r69_lane"),
   ("r83_left", "r69_left"),
   ("r83_right", "r69_right"),
   ("r83_row", "r69_row"),
   ("r83_value", "r69_value")]

private def regionStrings : List (String × String) :=
  [("vbmm_2", "vbmm_4"),
   ("vbmm_3", "vbmm_5"),
   ("vbmm_4", "vbmm_6"),
   ("vbmm_5", "vbmm_3"),
   ("vbmm_6", "vbmm_2"),
   ("vcat_2", "vcat_4"),
   ("vcat_4", "vcat_6"),
   ("vcat_6", "vcat_2"),
   ("vmul_20", "vmul_26"),
   ("vmul_26", "vmul_20"),
   ("vto_copy_20", "vto_copy_24"),
   ("vto_copy_22", "vto_copy_26"),
   ("vto_copy_23", "vto_copy_27"),
   ("vto_copy_24", "vto_copy_28"),
   ("vto_copy_26", "vto_copy_22"),
   ("vto_copy_27", "vto_copy_23"),
   ("vto_copy_28", "vto_copy_20")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_wgrad.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input1", "out", "vbmm_2", "vbmm_3",
   "vbmm_4", "vcat_2", "vcat_4", "vmm_3",
   "vmm_5", "vmm_6", "vmul_20", "vsoftmax",
   "vsoftmax_backward_data", "vto_copy_20", "vto_copy_22", "vto_copy_23",
   "vto_copy_24", "vto_copy_6"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceOutputSource
