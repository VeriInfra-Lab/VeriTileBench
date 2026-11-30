import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r49_col", "r58_col"),
   ("r49_group", "r58_group"),
   ("r49_lane", "r58_lane"),
   ("r49_left", "r58_left"),
   ("r49_right", "r58_right"),
   ("r49_row", "r58_row"),
   ("r49_value", "r58_value"),
   ("r53_value", "r62_value"),
   ("r53_z", "r62_z"),
   ("r54_value", "r63_value"),
   ("r54_z", "r63_z"),
   ("r55_col", "r64_col"),
   ("r55_lane", "r64_lane"),
   ("r55_left", "r64_left"),
   ("r55_right", "r64_right"),
   ("r55_row", "r64_row"),
   ("r55_value", "r64_value"),
   ("r56_value", "r65_value"),
   ("r56_z", "r65_z"),
   ("r57_value", "r66_value"),
   ("r57_z", "r66_z"),
   ("r58_col", "r49_col"),
   ("r58_group", "r49_group"),
   ("r58_lane", "r49_lane"),
   ("r58_left", "r49_left"),
   ("r58_right", "r49_right"),
   ("r58_row", "r49_row"),
   ("r58_value", "r67_value"),
   ("r58_z", "r67_z"),
   ("r59_value", "r68_value"),
   ("r59_z", "r68_z"),
   ("r60_value", "r69_value"),
   ("r60_z", "r69_z"),
   ("r61_value", "r70_value"),
   ("r61_z", "r70_z"),
   ("r62_lane", "r71_lane"),
   ("r62_maximum", "r71_maximum"),
   ("r62_row_values", "r71_row_values"),
   ("r62_total", "r71_total"),
   ("r62_value", "r71_value"),
   ("r62_weights", "r71_weights"),
   ("r62_z", "r71_z"),
   ("r63_value", "r72_value"),
   ("r63_z", "r72_z"),
   ("r64_col", "r73_col"),
   ("r64_lane", "r73_lane"),
   ("r64_left", "r73_left"),
   ("r64_right", "r73_right"),
   ("r64_row", "r73_row"),
   ("r64_value", "r73_value"),
   ("r65_value", "r56_value"),
   ("r65_z", "r56_z"),
   ("r66_value", "r57_value"),
   ("r66_z", "r57_z"),
   ("r67_value", "r49_value"),
   ("r67_z", "r58_z"),
   ("r68_value", "r78_value"),
   ("r68_z", "r78_z"),
   ("r69_value", "r79_value"),
   ("r69_z", "r79_z"),
   ("r70_col", "r80_col"),
   ("r70_lane", "r80_lane"),
   ("r70_left", "r80_left"),
   ("r70_right", "r80_right"),
   ("r70_row", "r80_row"),
   ("r70_value", "r80_value"),
   ("r70_z", "r61_z"),
   ("r71_lane", "r62_lane"),
   ("r71_maximum", "r62_maximum"),
   ("r71_row_values", "r62_row_values"),
   ("r71_total", "r62_total"),
   ("r71_value", "r81_value"),
   ("r71_weights", "r62_weights"),
   ("r71_z", "r81_z"),
   ("r72_value", "r82_value"),
   ("r72_z", "r82_z"),
   ("r73_col", "r55_col"),
   ("r73_lane", "r55_lane"),
   ("r73_left", "r55_left"),
   ("r73_right", "r55_right"),
   ("r73_row", "r55_row"),
   ("r73_value", "r83_value"),
   ("r73_z", "r83_z"),
   ("r74_value", "r84_value"),
   ("r74_z", "r84_z"),
   ("r75_value", "r85_value"),
   ("r75_z", "r85_z"),
   ("r76_value", "r86_value"),
   ("r76_z", "r86_z"),
   ("r77_lane", "r87_lane"),
   ("r77_maximum", "r87_maximum"),
   ("r77_row_values", "r87_row_values"),
   ("r77_total", "r87_total"),
   ("r77_value", "r87_value"),
   ("r77_weights", "r87_weights"),
   ("r77_z", "r87_z"),
   ("r78_value", "r88_value"),
   ("r78_z", "r88_z"),
   ("r79_col", "r89_col"),
   ("r79_lane", "r89_lane"),
   ("r79_left", "r89_left"),
   ("r79_right", "r89_right"),
   ("r79_row", "r89_row"),
   ("r79_value", "r89_value"),
   ("r79_z", "r60_z"),
   ("r80_col", "r70_col"),
   ("r80_lane", "r70_lane"),
   ("r80_left", "r70_left"),
   ("r80_right", "r70_right"),
   ("r80_row", "r70_row"),
   ("r80_value", "r61_value"),
   ("r81_value", "r53_value"),
   ("r81_z", "r53_z"),
   ("r82_value", "r54_value"),
   ("r82_z", "r54_z"),
   ("r83_value", "r55_value"),
   ("r83_z", "r73_z"),
   ("r84_value", "r74_value"),
   ("r84_z", "r74_z"),
   ("r85_value", "r75_value"),
   ("r85_z", "r75_z"),
   ("r86_value", "r76_value"),
   ("r86_z", "r76_z"),
   ("r87_lane", "r77_lane"),
   ("r87_maximum", "r77_maximum"),
   ("r87_row_values", "r77_row_values"),
   ("r87_total", "r77_total"),
   ("r87_value", "r77_value"),
   ("r87_weights", "r77_weights"),
   ("r87_z", "r77_z"),
   ("r88_value", "r59_value"),
   ("r88_z", "r59_z"),
   ("r89_col", "r79_col"),
   ("r89_lane", "r79_lane"),
   ("r89_left", "r79_left"),
   ("r89_right", "r79_right"),
   ("r89_row", "r79_row"),
   ("r89_value", "r60_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm", "candidate_vbmm_2"),
   ("candidate_vbmm_1", "candidate_vbmm_3"),
   ("candidate_vbmm_2", "candidate_vbmm_4"),
   ("candidate_vbmm_3", "candidate_vbmm_1"),
   ("candidate_vbmm_4", "candidate_vbmm"),
   ("candidate_vmul_19", "candidate_vmul_23"),
   ("candidate_vmul_20", "candidate_vmul_24"),
   ("candidate_vmul_23", "candidate_vmul_19"),
   ("candidate_vmul_24", "candidate_vmul_20"),
   ("candidate_vsub", "candidate_vsub_2"),
   ("candidate_vsub_1", "candidate_vsub_3"),
   ("candidate_vsub_2", "candidate_vsub"),
   ("candidate_vsub_3", "candidate_vsub_1"),
   ("candidate_vto_copy_19", "candidate_vto_copy_24"),
   ("candidate_vto_copy_20", "candidate_vto_copy_5"),
   ("candidate_vto_copy_22", "candidate_vto_copy_31"),
   ("candidate_vto_copy_23", "candidate_vto_copy_32"),
   ("candidate_vto_copy_24", "candidate_vto_copy_33"),
   ("candidate_vto_copy_27", "candidate_vto_copy_36"),
   ("candidate_vto_copy_28", "candidate_vto_copy_37"),
   ("candidate_vto_copy_29", "candidate_vto_copy_38"),
   ("candidate_vto_copy_31", "candidate_vto_copy_22"),
   ("candidate_vto_copy_32", "candidate_vto_copy_23"),
   ("candidate_vto_copy_33", "candidate_vto_copy_19"),
   ("candidate_vto_copy_36", "candidate_vto_copy_27"),
   ("candidate_vto_copy_37", "candidate_vto_copy_28"),
   ("candidate_vto_copy_38", "candidate_vto_copy_29"),
   ("candidate_vto_copy_5", "candidate_vto_copy_20")]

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
   "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vgt",
   "candidate_vgt_1", "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmm_1",
   "candidate_vmm_3", "candidate_vmm_4", "candidate_vmm_5", "candidate_vmm_6",
   "candidate_vmul_19", "candidate_vmul_20", "candidate_vsoftmax", "candidate_vsoftmax_1",
   "candidate_vsub_2", "candidate_vsub_3", "candidate_vto_copy_19", "candidate_vto_copy_22",
   "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_27", "candidate_vto_copy_28",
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource
