import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightAdjointSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r107_col", "r113_col"),
   ("r107_group", "r113_group"),
   ("r107_lane", "r113_lane"),
   ("r107_left", "r113_left"),
   ("r107_right", "r113_right"),
   ("r107_row", "r113_row"),
   ("r107_value", "r137_value"),
   ("r108_value", "r138_value"),
   ("r108_z", "r117_z"),
   ("r109_value", "r136_value"),
   ("r109_z", "r127_z"),
   ("r110_col", "r107_col"),
   ("r110_group", "r107_group"),
   ("r110_lane", "r107_lane"),
   ("r110_left", "r107_left"),
   ("r110_right", "r107_right"),
   ("r110_row", "r107_row"),
   ("r110_value", "r107_value"),
   ("r111_value", "r108_value"),
   ("r111_z", "r108_z"),
   ("r112_value", "r109_value"),
   ("r112_z", "r109_z"),
   ("r113_col", "r110_col"),
   ("r113_group", "r110_group"),
   ("r113_lane", "r110_lane"),
   ("r113_left", "r110_left"),
   ("r113_right", "r110_right"),
   ("r113_row", "r110_row"),
   ("r113_value", "r110_value"),
   ("r113_z", "r137_z"),
   ("r114_value", "r111_value"),
   ("r114_z", "r111_z"),
   ("r115_value", "r112_value"),
   ("r115_z", "r112_z"),
   ("r116_value", "r113_value"),
   ("r116_z", "r113_z"),
   ("r117_col", "r120_col"),
   ("r117_group", "r120_group"),
   ("r117_lane", "r120_lane"),
   ("r117_left", "r120_left"),
   ("r117_right", "r120_right"),
   ("r117_row", "r120_row"),
   ("r117_value", "r114_value"),
   ("r117_z", "r114_z"),
   ("r118_value", "r115_value"),
   ("r118_z", "r115_z"),
   ("r119_value", "r116_value"),
   ("r119_z", "r116_z"),
   ("r120_col", "r117_col"),
   ("r120_group", "r117_group"),
   ("r120_lane", "r117_lane"),
   ("r120_left", "r117_left"),
   ("r120_right", "r117_right"),
   ("r120_row", "r117_row"),
   ("r120_value", "r117_value"),
   ("r120_z", "r138_z"),
   ("r121_value", "r118_value"),
   ("r121_z", "r118_z"),
   ("r122_value", "r119_value"),
   ("r122_z", "r119_z"),
   ("r123_value", "r120_value"),
   ("r123_z", "r120_z"),
   ("r124_value", "r121_value"),
   ("r124_z", "r121_z"),
   ("r125_value", "r122_value"),
   ("r125_z", "r122_z"),
   ("r126_lane", "r129_lane"),
   ("r126_value", "r123_value"),
   ("r126_z", "r123_z"),
   ("r127_col", "r136_col"),
   ("r127_group", "r136_group"),
   ("r127_lane", "r136_lane"),
   ("r127_left", "r136_left"),
   ("r127_right", "r136_right"),
   ("r127_row", "r136_row"),
   ("r127_value", "r124_value"),
   ("r127_z", "r124_z"),
   ("r128_value", "r125_value"),
   ("r128_z", "r125_z"),
   ("r129_lane", "r126_lane"),
   ("r129_value", "r126_value"),
   ("r129_z", "r126_z"),
   ("r130_col", "r127_col"),
   ("r130_group", "r127_group"),
   ("r130_lane", "r127_lane"),
   ("r130_left", "r127_left"),
   ("r130_right", "r127_right"),
   ("r130_row", "r127_row"),
   ("r130_value", "r127_value"),
   ("r131_value", "r128_value"),
   ("r131_z", "r128_z"),
   ("r132_value", "r129_value"),
   ("r132_z", "r129_z"),
   ("r133_col", "r139_col"),
   ("r133_group", "r139_group"),
   ("r133_lane", "r139_lane"),
   ("r133_left", "r139_left"),
   ("r133_right", "r139_right"),
   ("r133_row", "r139_row"),
   ("r133_value", "r139_value"),
   ("r134_value", "r140_value"),
   ("r134_z", "r140_z"),
   ("r136_col", "r130_col"),
   ("r136_group", "r130_group"),
   ("r136_lane", "r130_lane"),
   ("r136_left", "r130_left"),
   ("r136_right", "r130_right"),
   ("r136_row", "r130_row"),
   ("r136_value", "r130_value"),
   ("r137_value", "r131_value"),
   ("r137_z", "r131_z"),
   ("r138_value", "r132_value"),
   ("r138_z", "r132_z"),
   ("r139_col", "r133_col"),
   ("r139_group", "r133_group"),
   ("r139_lane", "r133_lane"),
   ("r139_left", "r133_left"),
   ("r139_right", "r133_right"),
   ("r139_row", "r133_row"),
   ("r139_value", "r133_value"),
   ("r140_value", "r134_value"),
   ("r140_z", "r134_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vto_copy_44", "candidate_vto_copy_45"),
   ("candidate_vto_copy_45", "candidate_vto_copy_46"),
   ("candidate_vto_copy_46", "candidate_vto_copy_47"),
   ("candidate_vto_copy_47", "candidate_vto_copy_48"),
   ("candidate_vto_copy_48", "candidate_vto_copy_49"),
   ("candidate_vto_copy_49", "candidate_vto_copy_44"),
   ("candidate_vto_copy_50", "candidate_vto_copy_51"),
   ("candidate_vto_copy_51", "candidate_vto_copy_52"),
   ("candidate_vto_copy_52", "candidate_vto_copy_53"),
   ("candidate_vto_copy_53", "candidate_vto_copy_54"),
   ("candidate_vto_copy_54", "candidate_vto_copy_55"),
   ("candidate_vto_copy_55", "candidate_vto_copy_56"),
   ("candidate_vto_copy_56", "candidate_vto_copy_57"),
   ("candidate_vto_copy_57", "candidate_vto_copy_50"),
   ("candidate_vto_copy_58", "candidate_vto_copy_59"),
   ("candidate_vto_copy_59", "candidate_vto_copy_60"),
   ("candidate_vto_copy_60", "candidate_vto_copy_58")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_12", "candidate_vadd_13", "candidate_vbmm_12", "candidate_vbmm_13",
   "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_17", "candidate_vbmm_18",
   "candidate_vbmm_20", "candidate_vbmm_21", "candidate_vbmm_7", "candidate_vcat_3",
   "candidate_vcat_4", "candidate_vcat_5", "candidate_vcat_6", "candidate_vexp",
   "candidate_vexp_1", "candidate_vgt_4", "candidate_vgt_5", "candidate_vmasked_fill_6",
   "candidate_vmasked_fill_7", "candidate_vmm_8", "candidate_vmul_27", "candidate_vmul_28",
   "candidate_vmul_29", "candidate_vmul_31", "candidate_vmul_32", "candidate_vmul_33",
   "candidate_vmul_34", "candidate_vmul_36", "candidate_vsub_4", "candidate_vsub_5",
   "candidate_vsub_6", "candidate_vsub_7", "candidate_vsub_8", "candidate_vsub_9",
   "candidate_vsum_1", "candidate_vsum_2", "candidate_vto_copy_44", "candidate_vto_copy_45",
   "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_50",
   "candidate_vto_copy_51", "candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vto_copy_54",
   "candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vto_copy_58", "candidate_vto_copy_59"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightAdjointSource
