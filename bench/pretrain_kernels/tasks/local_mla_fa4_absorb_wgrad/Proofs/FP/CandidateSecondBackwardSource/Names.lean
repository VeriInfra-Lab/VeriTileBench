import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateSecondBackwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r103_value", "r127_value"),
   ("r103_z", "r118_z"),
   ("r104_value", "r128_value"),
   ("r104_z", "r128_z"),
   ("r105_value", "r129_value"),
   ("r105_z", "r108_z"),
   ("r106_value", "r103_value"),
   ("r106_z", "r103_z"),
   ("r107_value", "r104_value"),
   ("r107_z", "r104_z"),
   ("r108_col", "r111_col"),
   ("r108_group", "r111_group"),
   ("r108_lane", "r111_lane"),
   ("r108_left", "r111_left"),
   ("r108_right", "r111_right"),
   ("r108_row", "r111_row"),
   ("r108_value", "r105_value"),
   ("r108_z", "r105_z"),
   ("r109_value", "r106_value"),
   ("r109_z", "r106_z"),
   ("r110_value", "r107_value"),
   ("r110_z", "r107_z"),
   ("r111_col", "r108_col"),
   ("r111_group", "r108_group"),
   ("r111_lane", "r108_lane"),
   ("r111_left", "r108_left"),
   ("r111_right", "r108_right"),
   ("r111_row", "r108_row"),
   ("r111_value", "r108_value"),
   ("r111_z", "r129_z"),
   ("r112_value", "r109_value"),
   ("r112_z", "r109_z"),
   ("r113_value", "r110_value"),
   ("r113_z", "r110_z"),
   ("r114_value", "r111_value"),
   ("r114_z", "r111_z"),
   ("r115_value", "r112_value"),
   ("r115_z", "r112_z"),
   ("r116_value", "r113_value"),
   ("r116_z", "r113_z"),
   ("r117_lane", "r120_lane"),
   ("r117_value", "r114_value"),
   ("r117_z", "r114_z"),
   ("r118_col", "r127_col"),
   ("r118_group", "r127_group"),
   ("r118_lane", "r127_lane"),
   ("r118_left", "r127_left"),
   ("r118_right", "r127_right"),
   ("r118_row", "r127_row"),
   ("r118_value", "r115_value"),
   ("r118_z", "r115_z"),
   ("r119_value", "r116_value"),
   ("r119_z", "r116_z"),
   ("r120_lane", "r117_lane"),
   ("r120_value", "r117_value"),
   ("r120_z", "r117_z"),
   ("r121_col", "r118_col"),
   ("r121_group", "r118_group"),
   ("r121_lane", "r118_lane"),
   ("r121_left", "r118_left"),
   ("r121_right", "r118_right"),
   ("r121_row", "r118_row"),
   ("r121_value", "r118_value"),
   ("r122_value", "r119_value"),
   ("r122_z", "r119_z"),
   ("r123_value", "r120_value"),
   ("r123_z", "r120_z"),
   ("r124_col", "r130_col"),
   ("r124_group", "r130_group"),
   ("r124_lane", "r130_lane"),
   ("r124_left", "r130_left"),
   ("r124_right", "r130_right"),
   ("r124_row", "r130_row"),
   ("r124_value", "r130_value"),
   ("r125_value", "r131_value"),
   ("r125_z", "r131_z"),
   ("r127_col", "r121_col"),
   ("r127_group", "r121_group"),
   ("r127_lane", "r121_lane"),
   ("r127_left", "r121_left"),
   ("r127_right", "r121_right"),
   ("r127_row", "r121_row"),
   ("r127_value", "r121_value"),
   ("r128_value", "r122_value"),
   ("r128_z", "r122_z"),
   ("r129_value", "r123_value"),
   ("r129_z", "r123_z"),
   ("r130_col", "r124_col"),
   ("r130_group", "r124_group"),
   ("r130_lane", "r124_lane"),
   ("r130_left", "r124_left"),
   ("r130_right", "r124_right"),
   ("r130_row", "r124_row"),
   ("r130_value", "r124_value"),
   ("r131_value", "r125_value"),
   ("r131_z", "r125_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vto_copy_44", "candidate_vto_copy_45"),
   ("candidate_vto_copy_45", "candidate_vto_copy_46"),
   ("candidate_vto_copy_46", "candidate_vto_copy_47"),
   ("candidate_vto_copy_47", "candidate_vto_copy_48"),
   ("candidate_vto_copy_48", "candidate_vto_copy_49"),
   ("candidate_vto_copy_49", "candidate_vto_copy_44"),
   ("candidate_vto_copy_50", "candidate_vto_copy_51"),
   ("candidate_vto_copy_51", "candidate_vto_copy_52"),
   ("candidate_vto_copy_52", "candidate_vto_copy_50")]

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
   "candidate_vbmm_19", "candidate_vbmm_5", "candidate_vcat_3", "candidate_vcat_4",
   "candidate_vcat_5", "candidate_vcat_6", "candidate_vexp_1", "candidate_vgt_5",
   "candidate_vmasked_fill_7", "candidate_vmm_8", "candidate_vmul_28", "candidate_vmul_29",
   "candidate_vmul_30", "candidate_vmul_32", "candidate_vsub_10", "candidate_vsub_11",
   "candidate_vsub_9", "candidate_vsum_2", "candidate_vto_copy_44", "candidate_vto_copy_45",
   "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_50",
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateSecondBackwardSource
