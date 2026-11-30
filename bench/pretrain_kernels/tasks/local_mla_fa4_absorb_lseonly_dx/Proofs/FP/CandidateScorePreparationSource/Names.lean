import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateScorePreparationSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r70_value"),
   ("r100_z", "r70_z"),
   ("r101_value", "r71_value"),
   ("r101_z", "r71_z"),
   ("r102_value", "r72_value"),
   ("r102_z", "r72_z"),
   ("r103_value", "r73_value"),
   ("r103_z", "r73_z"),
   ("r104_lane", "r77_lane"),
   ("r104_maximum", "r77_maximum"),
   ("r104_row_values", "r77_row_values"),
   ("r104_total", "r77_total"),
   ("r104_value", "r77_value"),
   ("r104_weights", "r77_weights"),
   ("r104_z", "r77_z"),
   ("r49_col", "r82_col"),
   ("r49_lane", "r82_lane"),
   ("r49_left", "r82_left"),
   ("r49_right", "r82_right"),
   ("r49_row", "r82_row"),
   ("r49_value", "r82_value"),
   ("r50_col", "r83_col"),
   ("r50_group", "r83_group"),
   ("r50_lane", "r83_lane"),
   ("r50_left", "r83_left"),
   ("r50_right", "r83_right"),
   ("r50_row", "r83_row"),
   ("r50_value", "r83_value"),
   ("r51_col", "r84_col"),
   ("r51_group", "r84_group"),
   ("r51_lane", "r84_lane"),
   ("r51_left", "r84_left"),
   ("r51_right", "r84_right"),
   ("r51_row", "r84_row"),
   ("r51_value", "r84_value"),
   ("r52_value", "r85_value"),
   ("r52_z", "r85_z"),
   ("r53_value", "r86_value"),
   ("r53_z", "r86_z"),
   ("r54_value", "r87_value"),
   ("r54_z", "r87_z"),
   ("r55_value", "r88_value"),
   ("r55_z", "r88_z"),
   ("r56_col", "r89_col"),
   ("r56_group", "r89_group"),
   ("r56_lane", "r89_lane"),
   ("r56_left", "r89_left"),
   ("r56_right", "r89_right"),
   ("r56_row", "r89_row"),
   ("r56_value", "r89_value"),
   ("r57_value", "r90_value"),
   ("r57_z", "r90_z"),
   ("r58_value", "r91_value"),
   ("r58_z", "r91_z"),
   ("r59_value", "r92_value"),
   ("r59_z", "r92_z"),
   ("r60_value", "r93_value"),
   ("r60_z", "r93_z"),
   ("r61_value", "r94_value"),
   ("r61_z", "r94_z"),
   ("r65_lane", "r95_lane"),
   ("r65_maximum", "r95_maximum"),
   ("r65_row_values", "r95_row_values"),
   ("r65_total", "r95_total"),
   ("r65_value", "r95_value"),
   ("r65_weights", "r95_weights"),
   ("r65_z", "r95_z"),
   ("r66_value", "r96_value"),
   ("r66_z", "r96_z"),
   ("r67_value", "r97_value"),
   ("r67_z", "r97_z"),
   ("r68_col", "r98_col"),
   ("r68_group", "r98_group"),
   ("r68_lane", "r98_lane"),
   ("r68_left", "r98_left"),
   ("r68_right", "r98_right"),
   ("r68_row", "r98_row"),
   ("r68_value", "r98_value"),
   ("r69_value", "r99_value"),
   ("r69_z", "r99_z"),
   ("r70_value", "r100_value"),
   ("r70_z", "r100_z"),
   ("r71_value", "r101_value"),
   ("r71_z", "r101_z"),
   ("r72_value", "r102_value"),
   ("r72_z", "r102_z"),
   ("r73_value", "r103_value"),
   ("r73_z", "r103_z"),
   ("r77_lane", "r104_lane"),
   ("r77_maximum", "r104_maximum"),
   ("r77_row_values", "r104_row_values"),
   ("r77_total", "r104_total"),
   ("r77_value", "r104_value"),
   ("r77_weights", "r104_weights"),
   ("r77_z", "r104_z"),
   ("r82_col", "r49_col"),
   ("r82_lane", "r49_lane"),
   ("r82_left", "r49_left"),
   ("r82_right", "r49_right"),
   ("r82_row", "r49_row"),
   ("r82_value", "r49_value"),
   ("r83_col", "r50_col"),
   ("r83_group", "r50_group"),
   ("r83_lane", "r50_lane"),
   ("r83_left", "r50_left"),
   ("r83_right", "r50_right"),
   ("r83_row", "r50_row"),
   ("r83_value", "r50_value"),
   ("r84_col", "r51_col"),
   ("r84_group", "r51_group"),
   ("r84_lane", "r51_lane"),
   ("r84_left", "r51_left"),
   ("r84_right", "r51_right"),
   ("r84_row", "r51_row"),
   ("r84_value", "r51_value"),
   ("r85_value", "r52_value"),
   ("r85_z", "r52_z"),
   ("r86_value", "r53_value"),
   ("r86_z", "r53_z"),
   ("r87_value", "r54_value"),
   ("r87_z", "r54_z"),
   ("r88_value", "r55_value"),
   ("r88_z", "r55_z"),
   ("r89_col", "r56_col"),
   ("r89_group", "r56_group"),
   ("r89_lane", "r56_lane"),
   ("r89_left", "r56_left"),
   ("r89_right", "r56_right"),
   ("r89_row", "r56_row"),
   ("r89_value", "r56_value"),
   ("r90_value", "r57_value"),
   ("r90_z", "r57_z"),
   ("r91_value", "r58_value"),
   ("r91_z", "r58_z"),
   ("r92_value", "r59_value"),
   ("r92_z", "r59_z"),
   ("r93_value", "r60_value"),
   ("r93_z", "r60_z"),
   ("r94_value", "r61_value"),
   ("r94_z", "r61_z"),
   ("r95_lane", "r65_lane"),
   ("r95_maximum", "r65_maximum"),
   ("r95_row_values", "r65_row_values"),
   ("r95_total", "r65_total"),
   ("r95_value", "r65_value"),
   ("r95_weights", "r65_weights"),
   ("r95_z", "r65_z"),
   ("r96_value", "r66_value"),
   ("r96_z", "r66_z"),
   ("r97_value", "r67_value"),
   ("r97_z", "r67_z"),
   ("r98_col", "r68_col"),
   ("r98_group", "r68_group"),
   ("r98_lane", "r68_lane"),
   ("r98_left", "r68_left"),
   ("r98_right", "r68_right"),
   ("r98_row", "r68_row"),
   ("r98_value", "r68_value"),
   ("r99_value", "r69_value"),
   ("r99_z", "r69_z")]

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
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vbmm_4", "candidate_vbmm_5",
   "candidate_vbmm_6", "candidate_vbmm_8", "candidate_vcat", "candidate_vcat_1",
   "candidate_vcat_3", "candidate_vcat_4", "candidate_vgt_2", "candidate_vgt_3",
   "candidate_vlogsumexp_2", "candidate_vlogsumexp_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5",
   "candidate_vmm_1", "candidate_vmm_8", "candidate_vmul_21", "candidate_vmul_22",
   "candidate_vsub_4", "candidate_vsub_5", "candidate_vto_copy_19", "candidate_vto_copy_30",
   "candidate_vto_copy_31", "candidate_vto_copy_33", "candidate_vto_copy_34", "candidate_vto_copy_5",
   "candidate_vto_copy_6", "input1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateScorePreparationSource
