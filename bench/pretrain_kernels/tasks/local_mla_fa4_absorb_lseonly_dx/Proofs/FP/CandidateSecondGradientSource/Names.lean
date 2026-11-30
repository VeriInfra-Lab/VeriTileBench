import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateSecondGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r106_value", "r132_value"),
   ("r106_z", "r132_z"),
   ("r107_value", "r133_value"),
   ("r107_z", "r133_z"),
   ("r108_value", "r134_value"),
   ("r108_z", "r134_z"),
   ("r109_value", "r135_value"),
   ("r109_z", "r135_z"),
   ("r111_col", "r137_col"),
   ("r111_group", "r137_group"),
   ("r111_lane", "r137_lane"),
   ("r111_left", "r137_left"),
   ("r111_right", "r137_right"),
   ("r111_row", "r137_row"),
   ("r111_value", "r137_value"),
   ("r112_value", "r138_value"),
   ("r112_z", "r138_z"),
   ("r113_value", "r139_value"),
   ("r113_z", "r139_z"),
   ("r114_value", "r140_value"),
   ("r114_z", "r140_z"),
   ("r115_value", "r141_value"),
   ("r115_z", "r141_z"),
   ("r116_value", "r142_value"),
   ("r116_z", "r142_z"),
   ("r117_value", "r143_value"),
   ("r117_z", "r143_z"),
   ("r118_value", "r144_value"),
   ("r118_z", "r144_z"),
   ("r119_value", "r145_value"),
   ("r119_z", "r145_z"),
   ("r120_lane", "r146_lane"),
   ("r120_value", "r146_value"),
   ("r120_z", "r146_z"),
   ("r121_col", "r147_col"),
   ("r121_group", "r147_group"),
   ("r121_lane", "r147_lane"),
   ("r121_left", "r147_left"),
   ("r121_right", "r147_right"),
   ("r121_row", "r147_row"),
   ("r121_value", "r147_value"),
   ("r122_value", "r148_value"),
   ("r122_z", "r148_z"),
   ("r123_value", "r149_value"),
   ("r123_z", "r149_z"),
   ("r124_col", "r150_col"),
   ("r124_group", "r150_group"),
   ("r124_lane", "r150_lane"),
   ("r124_left", "r150_left"),
   ("r124_right", "r150_right"),
   ("r124_row", "r150_row"),
   ("r124_value", "r150_value"),
   ("r125_value", "r151_value"),
   ("r125_z", "r151_z"),
   ("r126_value", "r152_value"),
   ("r126_z", "r152_z"),
   ("r127_col", "r153_col"),
   ("r127_group", "r153_group"),
   ("r127_lane", "r153_lane"),
   ("r127_left", "r153_left"),
   ("r127_right", "r153_right"),
   ("r127_row", "r153_row"),
   ("r127_value", "r153_value"),
   ("r128_value", "r154_value"),
   ("r128_z", "r154_z"),
   ("r129_value", "r155_value"),
   ("r129_z", "r155_z"),
   ("r130_col", "r156_col"),
   ("r130_group", "r156_group"),
   ("r130_lane", "r156_lane"),
   ("r130_left", "r156_left"),
   ("r130_right", "r156_right"),
   ("r130_row", "r156_row"),
   ("r130_value", "r156_value"),
   ("r131_value", "r157_value"),
   ("r131_z", "r157_z"),
   ("r132_value", "r158_value"),
   ("r132_z", "r158_z"),
   ("r133_value", "r159_value"),
   ("r133_z", "r159_z"),
   ("r134_value", "r160_value"),
   ("r134_z", "r160_z"),
   ("r135_value", "r109_value"),
   ("r135_z", "r109_z"),
   ("r137_col", "r111_col"),
   ("r137_group", "r111_group"),
   ("r137_lane", "r111_lane"),
   ("r137_left", "r111_left"),
   ("r137_right", "r111_right"),
   ("r137_row", "r111_row"),
   ("r137_value", "r111_value"),
   ("r138_value", "r112_value"),
   ("r138_z", "r112_z"),
   ("r139_value", "r113_value"),
   ("r139_z", "r113_z"),
   ("r140_value", "r114_value"),
   ("r140_z", "r114_z"),
   ("r141_value", "r115_value"),
   ("r141_z", "r115_z"),
   ("r142_value", "r116_value"),
   ("r142_z", "r116_z"),
   ("r143_value", "r117_value"),
   ("r143_z", "r117_z"),
   ("r144_value", "r118_value"),
   ("r144_z", "r118_z"),
   ("r145_value", "r119_value"),
   ("r145_z", "r119_z"),
   ("r146_lane", "r120_lane"),
   ("r146_value", "r120_value"),
   ("r146_z", "r120_z"),
   ("r147_col", "r121_col"),
   ("r147_group", "r121_group"),
   ("r147_lane", "r121_lane"),
   ("r147_left", "r121_left"),
   ("r147_right", "r121_right"),
   ("r147_row", "r121_row"),
   ("r147_value", "r121_value"),
   ("r148_value", "r122_value"),
   ("r148_z", "r122_z"),
   ("r149_value", "r123_value"),
   ("r149_z", "r123_z"),
   ("r150_col", "r124_col"),
   ("r150_group", "r124_group"),
   ("r150_lane", "r124_lane"),
   ("r150_left", "r124_left"),
   ("r150_right", "r124_right"),
   ("r150_row", "r124_row"),
   ("r150_value", "r124_value"),
   ("r151_value", "r125_value"),
   ("r151_z", "r125_z"),
   ("r152_value", "r126_value"),
   ("r152_z", "r126_z"),
   ("r153_col", "r127_col"),
   ("r153_group", "r127_group"),
   ("r153_lane", "r127_lane"),
   ("r153_left", "r127_left"),
   ("r153_right", "r127_right"),
   ("r153_row", "r127_row"),
   ("r153_value", "r127_value"),
   ("r154_value", "r128_value"),
   ("r154_z", "r128_z"),
   ("r155_value", "r129_value"),
   ("r155_z", "r129_z"),
   ("r156_col", "r130_col"),
   ("r156_group", "r130_group"),
   ("r156_lane", "r130_lane"),
   ("r156_left", "r130_left"),
   ("r156_right", "r130_right"),
   ("r156_row", "r130_row"),
   ("r156_value", "r130_value"),
   ("r157_value", "r131_value"),
   ("r157_z", "r131_z"),
   ("r158_value", "r106_value"),
   ("r158_z", "r106_z"),
   ("r159_value", "r107_value"),
   ("r159_z", "r107_z"),
   ("r160_value", "r108_value"),
   ("r160_z", "r108_z")]

private def regionStrings : List (String × String) := []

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
   "candidate_vcat_4", "candidate_vcat_6", "candidate_vcat_7", "candidate_vcat_8",
   "candidate_vcat_9", "candidate_vexp_1", "candidate_vgt_5", "candidate_vmasked_fill_7",
   "candidate_vmm_8", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30",
   "candidate_vmul_31", "candidate_vmul_32", "candidate_vsub_10", "candidate_vsub_11",
   "candidate_vsub_9", "candidate_vsum_2", "candidate_vto_copy_41", "candidate_vto_copy_42",
   "candidate_vto_copy_43", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46",
   "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49", "candidate_vto_copy_50",
   "candidate_vto_copy_51"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateSecondGradientSource
