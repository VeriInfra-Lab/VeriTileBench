import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateFirstGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r126_value"),
   ("r100_z", "r126_z"),
   ("r101_col", "r127_col"),
   ("r101_group", "r127_group"),
   ("r101_lane", "r127_lane"),
   ("r101_left", "r127_left"),
   ("r101_right", "r127_right"),
   ("r101_row", "r127_row"),
   ("r101_value", "r127_value"),
   ("r102_value", "r128_value"),
   ("r102_z", "r128_z"),
   ("r103_value", "r129_value"),
   ("r103_z", "r129_z"),
   ("r104_col", "r130_col"),
   ("r104_group", "r130_group"),
   ("r104_lane", "r130_lane"),
   ("r104_left", "r130_left"),
   ("r104_right", "r130_right"),
   ("r104_row", "r130_row"),
   ("r104_value", "r130_value"),
   ("r105_value", "r131_value"),
   ("r105_z", "r131_z"),
   ("r106_value", "r80_value"),
   ("r106_z", "r80_z"),
   ("r107_value", "r81_value"),
   ("r107_z", "r81_z"),
   ("r108_value", "r82_value"),
   ("r108_z", "r82_z"),
   ("r109_value", "r83_value"),
   ("r109_z", "r83_z"),
   ("r111_col", "r85_col"),
   ("r111_group", "r85_group"),
   ("r111_lane", "r85_lane"),
   ("r111_left", "r85_left"),
   ("r111_right", "r85_right"),
   ("r111_row", "r85_row"),
   ("r111_value", "r85_value"),
   ("r112_value", "r86_value"),
   ("r112_z", "r86_z"),
   ("r113_value", "r87_value"),
   ("r113_z", "r87_z"),
   ("r114_value", "r88_value"),
   ("r114_z", "r88_z"),
   ("r115_value", "r89_value"),
   ("r115_z", "r89_z"),
   ("r116_value", "r90_value"),
   ("r116_z", "r90_z"),
   ("r117_value", "r91_value"),
   ("r117_z", "r91_z"),
   ("r118_value", "r92_value"),
   ("r118_z", "r92_z"),
   ("r119_value", "r93_value"),
   ("r119_z", "r93_z"),
   ("r120_lane", "r94_lane"),
   ("r120_value", "r94_value"),
   ("r120_z", "r94_z"),
   ("r121_col", "r95_col"),
   ("r121_group", "r95_group"),
   ("r121_lane", "r95_lane"),
   ("r121_left", "r95_left"),
   ("r121_right", "r95_right"),
   ("r121_row", "r95_row"),
   ("r121_value", "r95_value"),
   ("r122_value", "r96_value"),
   ("r122_z", "r96_z"),
   ("r123_value", "r97_value"),
   ("r123_z", "r97_z"),
   ("r124_col", "r98_col"),
   ("r124_group", "r98_group"),
   ("r124_lane", "r98_lane"),
   ("r124_left", "r98_left"),
   ("r124_right", "r98_right"),
   ("r124_row", "r98_row"),
   ("r124_value", "r98_value"),
   ("r125_value", "r99_value"),
   ("r125_z", "r99_z"),
   ("r126_value", "r100_value"),
   ("r126_z", "r100_z"),
   ("r127_col", "r101_col"),
   ("r127_group", "r101_group"),
   ("r127_lane", "r101_lane"),
   ("r127_left", "r101_left"),
   ("r127_right", "r101_right"),
   ("r127_row", "r101_row"),
   ("r127_value", "r101_value"),
   ("r128_value", "r102_value"),
   ("r128_z", "r102_z"),
   ("r129_value", "r103_value"),
   ("r129_z", "r103_z"),
   ("r130_col", "r104_col"),
   ("r130_group", "r104_group"),
   ("r130_lane", "r104_lane"),
   ("r130_left", "r104_left"),
   ("r130_right", "r104_right"),
   ("r130_row", "r104_row"),
   ("r130_value", "r104_value"),
   ("r131_value", "r105_value"),
   ("r131_z", "r105_z"),
   ("r80_value", "r106_value"),
   ("r80_z", "r106_z"),
   ("r81_value", "r107_value"),
   ("r81_z", "r107_z"),
   ("r82_value", "r108_value"),
   ("r82_z", "r108_z"),
   ("r83_value", "r109_value"),
   ("r83_z", "r109_z"),
   ("r85_col", "r111_col"),
   ("r85_group", "r111_group"),
   ("r85_lane", "r111_lane"),
   ("r85_left", "r111_left"),
   ("r85_right", "r111_right"),
   ("r85_row", "r111_row"),
   ("r85_value", "r111_value"),
   ("r86_value", "r112_value"),
   ("r86_z", "r112_z"),
   ("r87_value", "r113_value"),
   ("r87_z", "r113_z"),
   ("r88_value", "r114_value"),
   ("r88_z", "r114_z"),
   ("r89_value", "r115_value"),
   ("r89_z", "r115_z"),
   ("r90_value", "r116_value"),
   ("r90_z", "r116_z"),
   ("r91_value", "r117_value"),
   ("r91_z", "r117_z"),
   ("r92_value", "r118_value"),
   ("r92_z", "r118_z"),
   ("r93_value", "r119_value"),
   ("r93_z", "r119_z"),
   ("r94_lane", "r120_lane"),
   ("r94_value", "r120_value"),
   ("r94_z", "r120_z"),
   ("r95_col", "r121_col"),
   ("r95_group", "r121_group"),
   ("r95_lane", "r121_lane"),
   ("r95_left", "r121_left"),
   ("r95_right", "r121_right"),
   ("r95_row", "r121_row"),
   ("r95_value", "r121_value"),
   ("r96_value", "r122_value"),
   ("r96_z", "r122_z"),
   ("r97_value", "r123_value"),
   ("r97_z", "r123_z"),
   ("r98_col", "r124_col"),
   ("r98_group", "r124_group"),
   ("r98_lane", "r124_lane"),
   ("r98_left", "r124_left"),
   ("r98_right", "r124_right"),
   ("r98_row", "r124_row"),
   ("r98_value", "r124_value"),
   ("r99_value", "r125_value"),
   ("r99_z", "r125_z")]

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
  ["candidate_vadd_12", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12",
   "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_5", "candidate_vcat_3",
   "candidate_vcat_4", "candidate_vcat_6", "candidate_vexp", "candidate_vgt_4",
   "candidate_vmasked_fill_6", "candidate_vmm_8", "candidate_vmul_23", "candidate_vmul_24",
   "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_27", "candidate_vsub_6",
   "candidate_vsub_7", "candidate_vsub_8", "candidate_vsum_1", "candidate_vto_copy_36",
   "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40",
   "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateFirstGradientSource
