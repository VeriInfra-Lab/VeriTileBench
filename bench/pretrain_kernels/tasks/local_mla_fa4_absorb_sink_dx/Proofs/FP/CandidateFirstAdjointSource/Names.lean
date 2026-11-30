import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateFirstAdjointSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_lane", "r94_lane"),
   ("r100_value", "r106_value"),
   ("r100_z", "r106_z"),
   ("r101_col", "r107_col"),
   ("r101_group", "r107_group"),
   ("r101_lane", "r107_lane"),
   ("r101_left", "r107_left"),
   ("r101_right", "r107_right"),
   ("r101_row", "r107_row"),
   ("r101_value", "r107_value"),
   ("r102_value", "r108_value"),
   ("r102_z", "r108_z"),
   ("r103_value", "r109_value"),
   ("r103_z", "r109_z"),
   ("r104_col", "r110_col"),
   ("r104_group", "r110_group"),
   ("r104_lane", "r110_lane"),
   ("r104_left", "r110_left"),
   ("r104_right", "r110_right"),
   ("r104_row", "r110_row"),
   ("r104_value", "r110_value"),
   ("r105_value", "r111_value"),
   ("r105_z", "r111_z"),
   ("r106_value", "r82_value"),
   ("r106_z", "r82_z"),
   ("r107_col", "r95_col"),
   ("r107_group", "r95_group"),
   ("r107_lane", "r95_lane"),
   ("r107_left", "r95_left"),
   ("r107_right", "r95_right"),
   ("r107_row", "r95_row"),
   ("r107_value", "r83_value"),
   ("r108_value", "r84_value"),
   ("r108_z", "r84_z"),
   ("r109_value", "r85_value"),
   ("r109_z", "r91_z"),
   ("r110_col", "r98_col"),
   ("r110_group", "r98_group"),
   ("r110_lane", "r98_lane"),
   ("r110_left", "r98_left"),
   ("r110_right", "r98_right"),
   ("r110_row", "r98_row"),
   ("r110_value", "r80_value"),
   ("r111_value", "r81_value"),
   ("r111_z", "r81_z"),
   ("r80_value", "r86_value"),
   ("r80_z", "r86_z"),
   ("r81_value", "r87_value"),
   ("r81_z", "r87_z"),
   ("r82_value", "r88_value"),
   ("r82_z", "r88_z"),
   ("r83_value", "r89_value"),
   ("r83_z", "r89_z"),
   ("r84_value", "r90_value"),
   ("r84_z", "r90_z"),
   ("r85_col", "r91_col"),
   ("r85_group", "r91_group"),
   ("r85_lane", "r91_lane"),
   ("r85_left", "r91_left"),
   ("r85_right", "r91_right"),
   ("r85_row", "r91_row"),
   ("r85_value", "r91_value"),
   ("r86_value", "r92_value"),
   ("r86_z", "r92_z"),
   ("r87_value", "r93_value"),
   ("r87_z", "r93_z"),
   ("r88_value", "r94_value"),
   ("r88_z", "r94_z"),
   ("r89_value", "r95_value"),
   ("r89_z", "r95_z"),
   ("r90_value", "r96_value"),
   ("r90_z", "r96_z"),
   ("r91_col", "r85_col"),
   ("r91_group", "r85_group"),
   ("r91_lane", "r85_lane"),
   ("r91_left", "r85_left"),
   ("r91_right", "r85_right"),
   ("r91_row", "r85_row"),
   ("r91_value", "r97_value"),
   ("r91_z", "r97_z"),
   ("r92_value", "r98_value"),
   ("r92_z", "r98_z"),
   ("r93_value", "r99_value"),
   ("r93_z", "r99_z"),
   ("r94_lane", "r100_lane"),
   ("r94_value", "r100_value"),
   ("r94_z", "r100_z"),
   ("r95_col", "r101_col"),
   ("r95_group", "r101_group"),
   ("r95_lane", "r101_lane"),
   ("r95_left", "r101_left"),
   ("r95_right", "r101_right"),
   ("r95_row", "r101_row"),
   ("r95_value", "r101_value"),
   ("r95_z", "r83_z"),
   ("r96_value", "r102_value"),
   ("r96_z", "r102_z"),
   ("r97_value", "r103_value"),
   ("r97_z", "r103_z"),
   ("r98_col", "r104_col"),
   ("r98_group", "r104_group"),
   ("r98_lane", "r104_lane"),
   ("r98_left", "r104_left"),
   ("r98_right", "r104_right"),
   ("r98_row", "r104_row"),
   ("r98_value", "r104_value"),
   ("r98_z", "r80_z"),
   ("r99_value", "r105_value"),
   ("r99_z", "r105_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vcat_10", "candidate_vcat_4"),
   ("candidate_vcat_3", "candidate_vcat_5"),
   ("candidate_vcat_4", "candidate_vcat_6"),
   ("candidate_vcat_5", "candidate_vcat_9"),
   ("candidate_vcat_6", "candidate_vcat_10"),
   ("candidate_vcat_9", "candidate_vcat_3"),
   ("candidate_vmul_23", "candidate_vmul_24"),
   ("candidate_vmul_24", "candidate_vmul_25"),
   ("candidate_vmul_25", "candidate_vmul_26"),
   ("candidate_vmul_26", "candidate_vmul_27"),
   ("candidate_vmul_27", "candidate_vmul_28"),
   ("candidate_vmul_28", "candidate_vmul_23"),
   ("candidate_vto_copy_36", "candidate_vto_copy_42"),
   ("candidate_vto_copy_37", "candidate_vto_copy_43"),
   ("candidate_vto_copy_38", "candidate_vto_copy_44"),
   ("candidate_vto_copy_39", "candidate_vto_copy_45"),
   ("candidate_vto_copy_40", "candidate_vto_copy_46"),
   ("candidate_vto_copy_41", "candidate_vto_copy_47"),
   ("candidate_vto_copy_42", "candidate_vto_copy_48"),
   ("candidate_vto_copy_43", "candidate_vto_copy_49"),
   ("candidate_vto_copy_44", "candidate_vto_copy_38"),
   ("candidate_vto_copy_45", "candidate_vto_copy_39"),
   ("candidate_vto_copy_46", "candidate_vto_copy_40"),
   ("candidate_vto_copy_47", "candidate_vto_copy_41"),
   ("candidate_vto_copy_48", "candidate_vto_copy_36"),
   ("candidate_vto_copy_49", "candidate_vto_copy_37")]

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
   "candidate_vcat_4", "candidate_vcat_5", "candidate_vcat_6", "candidate_vexp",
   "candidate_vgt_4", "candidate_vmasked_fill_6", "candidate_vmm_8", "candidate_vmul_23",
   "candidate_vmul_24", "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_27",
   "candidate_vsub_6", "candidate_vsub_7", "candidate_vsub_8", "candidate_vsum_1",
   "candidate_vto_copy_36", "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39",
   "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateFirstAdjointSource
