import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateSecondBackwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r106_value", "r116_value"),
   ("r106_z", "r116_z"),
   ("r107_value", "r117_value"),
   ("r107_z", "r117_z"),
   ("r108_value", "r118_value"),
   ("r108_z", "r118_z"),
   ("r109_value", "r119_value"),
   ("r109_z", "r119_z"),
   ("r111_col", "r121_col"),
   ("r111_group", "r121_group"),
   ("r111_lane", "r121_lane"),
   ("r111_left", "r121_left"),
   ("r111_right", "r121_right"),
   ("r111_row", "r121_row"),
   ("r111_value", "r121_value"),
   ("r112_value", "r122_value"),
   ("r112_z", "r122_z"),
   ("r113_value", "r123_value"),
   ("r113_z", "r123_z"),
   ("r114_value", "r124_value"),
   ("r114_z", "r124_z"),
   ("r115_value", "r125_value"),
   ("r115_z", "r125_z"),
   ("r116_value", "r126_value"),
   ("r116_z", "r126_z"),
   ("r117_value", "r127_value"),
   ("r117_z", "r127_z"),
   ("r118_value", "r128_value"),
   ("r118_z", "r128_z"),
   ("r119_value", "r129_value"),
   ("r119_z", "r129_z"),
   ("r120_lane", "r130_lane"),
   ("r120_value", "r130_value"),
   ("r120_z", "r130_z"),
   ("r121_col", "r131_col"),
   ("r121_group", "r131_group"),
   ("r121_lane", "r131_lane"),
   ("r121_left", "r131_left"),
   ("r121_right", "r131_right"),
   ("r121_row", "r131_row"),
   ("r121_value", "r131_value"),
   ("r122_value", "r132_value"),
   ("r122_z", "r132_z"),
   ("r123_value", "r133_value"),
   ("r123_z", "r133_z"),
   ("r124_col", "r134_col"),
   ("r124_group", "r134_group"),
   ("r124_lane", "r134_lane"),
   ("r124_left", "r134_left"),
   ("r124_right", "r134_right"),
   ("r124_row", "r134_row"),
   ("r124_value", "r134_value"),
   ("r124_z", "r114_z"),
   ("r125_value", "r135_value"),
   ("r125_z", "r135_z"),
   ("r126_value", "r136_value"),
   ("r126_z", "r136_z"),
   ("r127_col", "r137_col"),
   ("r127_group", "r137_group"),
   ("r127_lane", "r137_lane"),
   ("r127_left", "r137_left"),
   ("r127_right", "r137_right"),
   ("r127_row", "r137_row"),
   ("r127_value", "r137_value"),
   ("r127_z", "r107_z"),
   ("r128_value", "r138_value"),
   ("r128_z", "r138_z"),
   ("r129_value", "r139_value"),
   ("r129_z", "r139_z"),
   ("r130_col", "r140_col"),
   ("r130_group", "r140_group"),
   ("r130_lane", "r140_lane"),
   ("r130_left", "r140_left"),
   ("r130_right", "r140_right"),
   ("r130_row", "r140_row"),
   ("r130_value", "r140_value"),
   ("r130_z", "r120_z"),
   ("r131_col", "r111_col"),
   ("r131_group", "r111_group"),
   ("r131_lane", "r111_lane"),
   ("r131_left", "r111_left"),
   ("r131_right", "r111_right"),
   ("r131_row", "r111_row"),
   ("r131_value", "r141_value"),
   ("r131_z", "r141_z"),
   ("r132_value", "r112_value"),
   ("r132_z", "r112_z"),
   ("r133_value", "r113_value"),
   ("r133_z", "r113_z"),
   ("r134_col", "r124_col"),
   ("r134_group", "r124_group"),
   ("r134_lane", "r124_lane"),
   ("r134_left", "r124_left"),
   ("r134_right", "r124_right"),
   ("r134_row", "r124_row"),
   ("r134_value", "r114_value"),
   ("r135_value", "r115_value"),
   ("r135_z", "r115_z"),
   ("r136_value", "r106_value"),
   ("r136_z", "r106_z"),
   ("r137_col", "r127_col"),
   ("r137_group", "r127_group"),
   ("r137_lane", "r127_lane"),
   ("r137_left", "r127_left"),
   ("r137_right", "r127_right"),
   ("r137_row", "r127_row"),
   ("r137_value", "r107_value"),
   ("r138_value", "r108_value"),
   ("r138_z", "r108_z"),
   ("r139_value", "r109_value"),
   ("r139_z", "r109_z"),
   ("r140_col", "r130_col"),
   ("r140_group", "r130_group"),
   ("r140_lane", "r120_lane"),
   ("r140_left", "r130_left"),
   ("r140_right", "r130_right"),
   ("r140_row", "r130_row"),
   ("r140_value", "r120_value"),
   ("r141_value", "r111_value"),
   ("r141_z", "r131_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_11", "candidate_vadd_13"),
   ("candidate_vadd_13", "candidate_vadd_11"),
   ("candidate_vbmm_11", "candidate_vbmm_19"),
   ("candidate_vbmm_12", "candidate_vbmm_16"),
   ("candidate_vbmm_13", "candidate_vbmm_17"),
   ("candidate_vbmm_14", "candidate_vbmm_18"),
   ("candidate_vbmm_15", "candidate_vbmm_11"),
   ("candidate_vbmm_16", "candidate_vbmm_12"),
   ("candidate_vbmm_17", "candidate_vbmm_13"),
   ("candidate_vbmm_18", "candidate_vbmm_14"),
   ("candidate_vbmm_19", "candidate_vbmm_15"),
   ("candidate_vcat_3", "candidate_vcat_4"),
   ("candidate_vcat_4", "candidate_vcat_5"),
   ("candidate_vcat_5", "candidate_vcat_6"),
   ("candidate_vcat_6", "candidate_vcat_3"),
   ("candidate_vgt_3", "candidate_vgt_5"),
   ("candidate_vgt_5", "candidate_vgt_3"),
   ("candidate_vmasked_fill_5", "candidate_vmasked_fill_7"),
   ("candidate_vmasked_fill_7", "candidate_vmasked_fill_5"),
   ("candidate_vmul_26", "candidate_vmul_32"),
   ("candidate_vmul_27", "candidate_vmul_31"),
   ("candidate_vmul_28", "candidate_vmul_26"),
   ("candidate_vmul_29", "candidate_vmul_27"),
   ("candidate_vmul_30", "candidate_vmul_28"),
   ("candidate_vmul_31", "candidate_vmul_29"),
   ("candidate_vmul_32", "candidate_vmul_30"),
   ("candidate_vsub_10", "candidate_vsub_8"),
   ("candidate_vsub_11", "candidate_vsub_9"),
   ("candidate_vsub_7", "candidate_vsub_11"),
   ("candidate_vsub_8", "candidate_vsub_10"),
   ("candidate_vsub_9", "candidate_vsub_7"),
   ("candidate_vto_copy_38", "candidate_vto_copy_50"),
   ("candidate_vto_copy_39", "candidate_vto_copy_51"),
   ("candidate_vto_copy_40", "candidate_vto_copy_46"),
   ("candidate_vto_copy_41", "candidate_vto_copy_47"),
   ("candidate_vto_copy_42", "candidate_vto_copy_48"),
   ("candidate_vto_copy_43", "candidate_vto_copy_49"),
   ("candidate_vto_copy_44", "candidate_vto_copy_38"),
   ("candidate_vto_copy_45", "candidate_vto_copy_39"),
   ("candidate_vto_copy_46", "candidate_vto_copy_40"),
   ("candidate_vto_copy_47", "candidate_vto_copy_41"),
   ("candidate_vto_copy_48", "candidate_vto_copy_42"),
   ("candidate_vto_copy_49", "candidate_vto_copy_43"),
   ("candidate_vto_copy_50", "candidate_vto_copy_44"),
   ("candidate_vto_copy_51", "candidate_vto_copy_45")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_dx.WitnessBounds.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_13", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_17",
   "candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_5", "candidate_vcat_3",
   "candidate_vcat_4", "candidate_vcat_6", "candidate_vexp_1", "candidate_vgt_5",
   "candidate_vmasked_fill_7", "candidate_vmm_8", "candidate_vmul_28", "candidate_vmul_29",
   "candidate_vmul_30", "candidate_vmul_31", "candidate_vmul_32", "candidate_vsub_10",
   "candidate_vsub_11", "candidate_vsub_9", "candidate_vsum_2", "candidate_vto_copy_44",
   "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48",
   "candidate_vto_copy_49", "candidate_vto_copy_50", "candidate_vto_copy_51"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateSecondBackwardSource
