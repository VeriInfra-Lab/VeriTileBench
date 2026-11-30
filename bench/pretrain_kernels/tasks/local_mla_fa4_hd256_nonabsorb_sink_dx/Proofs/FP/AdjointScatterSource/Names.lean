import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.AdjointScatterSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r108_value"),
   ("r100_z", "r108_z"),
   ("r101_value", "r109_value"),
   ("r101_z", "r109_z"),
   ("r102_col", "r94_col"),
   ("r102_group", "r94_group"),
   ("r102_lane", "r94_lane"),
   ("r102_left", "r94_left"),
   ("r102_right", "r94_right"),
   ("r102_row", "r94_row"),
   ("r102_value", "r110_value"),
   ("r102_z", "r110_z"),
   ("r103_value", "r95_value"),
   ("r103_z", "r95_z"),
   ("r104_value", "r96_value"),
   ("r104_z", "r96_z"),
   ("r105_value", "r97_value"),
   ("r105_z", "r97_z"),
   ("r106_value", "r98_value"),
   ("r106_z", "r98_z"),
   ("r107_value", "r99_value"),
   ("r107_z", "r99_z"),
   ("r108_value", "r100_value"),
   ("r108_z", "r100_z"),
   ("r109_value", "r101_value"),
   ("r109_z", "r101_z"),
   ("r110_value", "r94_value"),
   ("r110_z", "r102_z"),
   ("r81_col", "r88_col"),
   ("r81_group", "r88_group"),
   ("r81_lane", "r88_lane"),
   ("r81_left", "r88_left"),
   ("r81_right", "r88_right"),
   ("r81_row", "r88_row"),
   ("r81_value", "r88_value"),
   ("r82_value", "r89_value"),
   ("r82_z", "r89_z"),
   ("r83_value", "r90_value"),
   ("r83_z", "r90_z"),
   ("r84_value", "r91_value"),
   ("r84_z", "r91_z"),
   ("r85_value", "r92_value"),
   ("r85_z", "r92_z"),
   ("r86_value", "r93_value"),
   ("r86_z", "r93_z"),
   ("r88_col", "r81_col"),
   ("r88_group", "r81_group"),
   ("r88_lane", "r81_lane"),
   ("r88_left", "r81_left"),
   ("r88_right", "r81_right"),
   ("r88_row", "r81_row"),
   ("r88_value", "r81_value"),
   ("r89_value", "r82_value"),
   ("r89_z", "r82_z"),
   ("r90_value", "r83_value"),
   ("r90_z", "r83_z"),
   ("r91_value", "r84_value"),
   ("r91_z", "r84_z"),
   ("r92_value", "r85_value"),
   ("r92_z", "r85_z"),
   ("r93_value", "r86_value"),
   ("r93_z", "r86_z"),
   ("r94_col", "r102_col"),
   ("r94_group", "r102_group"),
   ("r94_lane", "r102_lane"),
   ("r94_left", "r102_left"),
   ("r94_right", "r102_right"),
   ("r94_row", "r102_row"),
   ("r94_value", "r102_value"),
   ("r95_value", "r103_value"),
   ("r95_z", "r103_z"),
   ("r96_value", "r104_value"),
   ("r96_z", "r104_z"),
   ("r97_value", "r105_value"),
   ("r97_z", "r105_z"),
   ("r98_value", "r106_value"),
   ("r98_z", "r106_z"),
   ("r99_value", "r107_value"),
   ("r99_z", "r107_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vmul_21", "candidate_vmul_22"),
   ("candidate_vmul_22", "candidate_vmul_23"),
   ("candidate_vmul_23", "candidate_vmul_21"),
   ("candidate_vslice_backward", "candidate_vslice_backward_1"),
   ("candidate_vslice_backward_1", "candidate_vslice_backward_2"),
   ("candidate_vslice_backward_2", "candidate_vslice_backward_3"),
   ("candidate_vslice_backward_3", "candidate_vslice_backward_5"),
   ("candidate_vslice_backward_4", "candidate_vslice_backward_6"),
   ("candidate_vslice_backward_5", "candidate_vslice_backward_7"),
   ("candidate_vslice_backward_6", "candidate_vslice_backward_4"),
   ("candidate_vslice_backward_7", "candidate_vslice_backward"),
   ("candidate_vto_copy_21", "candidate_vto_copy_23"),
   ("candidate_vto_copy_23", "candidate_vto_copy_21"),
   ("candidate_vto_copy_24", "candidate_vto_copy_27"),
   ("candidate_vto_copy_27", "candidate_vto_copy_31"),
   ("candidate_vto_copy_28", "candidate_vto_copy_32"),
   ("candidate_vto_copy_30", "candidate_vto_copy_34"),
   ("candidate_vto_copy_31", "candidate_vto_copy_35"),
   ("candidate_vto_copy_32", "candidate_vto_copy_28"),
   ("candidate_vto_copy_34", "candidate_vto_copy_30"),
   ("candidate_vto_copy_35", "candidate_vto_copy_24")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm_10",
   "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_6", "candidate_vbmm_8",
   "candidate_vbmm_9", "candidate_vmul_21", "candidate_vmul_22", "candidate_vslice_backward",
   "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vslice_backward_4",
   "candidate_vslice_backward_5", "candidate_vto_copy_21", "candidate_vto_copy_24", "candidate_vto_copy_27",
   "candidate_vto_copy_28", "candidate_vto_copy_30", "candidate_vto_copy_31"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.AdjointScatterSource
