import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.SecondWeightSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r111_col", "r118_col"),
   ("r111_group", "r118_group"),
   ("r111_lane", "r118_lane"),
   ("r111_left", "r118_left"),
   ("r111_right", "r118_right"),
   ("r111_row", "r118_row"),
   ("r111_value", "r118_value"),
   ("r112_value", "r119_value"),
   ("r112_z", "r119_z"),
   ("r113_value", "r120_value"),
   ("r113_z", "r120_z"),
   ("r114_value", "r121_value"),
   ("r114_z", "r121_z"),
   ("r115_value", "r122_value"),
   ("r115_z", "r122_z"),
   ("r116_value", "r123_value"),
   ("r116_z", "r123_z"),
   ("r117_value", "r124_value"),
   ("r117_z", "r124_z"),
   ("r118_col", "r111_col"),
   ("r118_group", "r111_group"),
   ("r118_lane", "r111_lane"),
   ("r118_left", "r111_left"),
   ("r118_right", "r111_right"),
   ("r118_row", "r111_row"),
   ("r118_value", "r125_value"),
   ("r118_z", "r125_z"),
   ("r119_value", "r126_value"),
   ("r119_z", "r126_z"),
   ("r120_lane", "r127_lane"),
   ("r120_value", "r127_value"),
   ("r120_z", "r127_z"),
   ("r121_col", "r128_col"),
   ("r121_group", "r128_group"),
   ("r121_lane", "r128_lane"),
   ("r121_left", "r128_left"),
   ("r121_right", "r128_right"),
   ("r121_row", "r128_row"),
   ("r121_value", "r128_value"),
   ("r121_z", "r114_z"),
   ("r122_value", "r129_value"),
   ("r122_z", "r129_z"),
   ("r123_value", "r130_value"),
   ("r123_z", "r130_z"),
   ("r124_value", "r117_value"),
   ("r124_z", "r117_z"),
   ("r125_value", "r111_value"),
   ("r125_z", "r118_z"),
   ("r126_value", "r112_value"),
   ("r126_z", "r112_z"),
   ("r127_col", "r131_col"),
   ("r127_group", "r131_group"),
   ("r127_lane", "r131_lane"),
   ("r127_left", "r131_left"),
   ("r127_right", "r131_right"),
   ("r127_row", "r131_row"),
   ("r127_value", "r131_value"),
   ("r127_z", "r113_z"),
   ("r128_col", "r121_col"),
   ("r128_group", "r121_group"),
   ("r128_lane", "r121_lane"),
   ("r128_left", "r121_left"),
   ("r128_right", "r121_right"),
   ("r128_row", "r121_row"),
   ("r128_value", "r132_value"),
   ("r128_z", "r132_z"),
   ("r129_value", "r133_value"),
   ("r129_z", "r133_z"),
   ("r130_col", "r134_col"),
   ("r130_group", "r134_group"),
   ("r130_lane", "r134_lane"),
   ("r130_left", "r134_left"),
   ("r130_right", "r134_right"),
   ("r130_row", "r134_row"),
   ("r130_value", "r134_value"),
   ("r130_z", "r116_z"),
   ("r131_col", "r127_col"),
   ("r131_group", "r127_group"),
   ("r131_lane", "r120_lane"),
   ("r131_left", "r127_left"),
   ("r131_right", "r127_right"),
   ("r131_row", "r127_row"),
   ("r131_value", "r135_value"),
   ("r131_z", "r135_z"),
   ("r132_value", "r114_value"),
   ("r132_z", "r128_z"),
   ("r133_value", "r115_value"),
   ("r133_z", "r115_z"),
   ("r134_col", "r130_col"),
   ("r134_group", "r130_group"),
   ("r134_lane", "r130_lane"),
   ("r134_left", "r130_left"),
   ("r134_right", "r130_right"),
   ("r134_row", "r130_row"),
   ("r134_value", "r116_value"),
   ("r135_value", "r113_value"),
   ("r135_z", "r131_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_11", "candidate_vadd_13"),
   ("candidate_vadd_13", "candidate_vadd_11"),
   ("candidate_vbmm_11", "candidate_vbmm_19"),
   ("candidate_vbmm_12", "candidate_vbmm_16"),
   ("candidate_vbmm_14", "candidate_vbmm_18"),
   ("candidate_vbmm_15", "candidate_vbmm_11"),
   ("candidate_vbmm_16", "candidate_vbmm_12"),
   ("candidate_vbmm_18", "candidate_vbmm_14"),
   ("candidate_vbmm_19", "candidate_vbmm_15"),
   ("candidate_vcat_3", "candidate_vcat_6"),
   ("candidate_vcat_6", "candidate_vcat_3"),
   ("candidate_vgt_3", "candidate_vgt_5"),
   ("candidate_vgt_5", "candidate_vgt_3"),
   ("candidate_vmasked_fill_5", "candidate_vmasked_fill_7"),
   ("candidate_vmasked_fill_7", "candidate_vmasked_fill_5"),
   ("candidate_vmul_26", "candidate_vmul_32"),
   ("candidate_vmul_27", "candidate_vmul_29"),
   ("candidate_vmul_28", "candidate_vmul_26"),
   ("candidate_vmul_29", "candidate_vmul_27"),
   ("candidate_vmul_30", "candidate_vmul_28"),
   ("candidate_vmul_32", "candidate_vmul_30"),
   ("candidate_vsub_10", "candidate_vsub_8"),
   ("candidate_vsub_11", "candidate_vsub_9"),
   ("candidate_vsub_7", "candidate_vsub_11"),
   ("candidate_vsub_8", "candidate_vsub_10"),
   ("candidate_vsub_9", "candidate_vsub_7"),
   ("candidate_vto_copy_39", "candidate_vto_copy_44"),
   ("candidate_vto_copy_40", "candidate_vto_copy_50"),
   ("candidate_vto_copy_41", "candidate_vto_copy_51"),
   ("candidate_vto_copy_42", "candidate_vto_copy_47"),
   ("candidate_vto_copy_43", "candidate_vto_copy_48"),
   ("candidate_vto_copy_44", "candidate_vto_copy_39"),
   ("candidate_vto_copy_45", "candidate_vto_copy_40"),
   ("candidate_vto_copy_46", "candidate_vto_copy_41"),
   ("candidate_vto_copy_47", "candidate_vto_copy_42"),
   ("candidate_vto_copy_48", "candidate_vto_copy_43"),
   ("candidate_vto_copy_50", "candidate_vto_copy_45"),
   ("candidate_vto_copy_51", "candidate_vto_copy_46")]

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
  ["candidate_vadd_13", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_18",
   "candidate_vbmm_19", "candidate_vcat_6", "candidate_vexp_1", "candidate_vgt_5",
   "candidate_vmasked_fill_7", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30",
   "candidate_vmul_32", "candidate_vsub_10", "candidate_vsub_11", "candidate_vsub_9",
   "candidate_vsum_2", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46",
   "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_50", "candidate_vto_copy_51"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.SecondWeightSource
