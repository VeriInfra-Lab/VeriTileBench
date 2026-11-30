import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateValueSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r74_col", "r87_col"),
   ("r74_group", "r87_group"),
   ("r74_lane", "r87_lane"),
   ("r74_left", "r87_left"),
   ("r74_right", "r87_right"),
   ("r74_row", "r87_row"),
   ("r74_value", "r87_value"),
   ("r80_col", "r74_col"),
   ("r80_group", "r74_group"),
   ("r80_lane", "r74_lane"),
   ("r80_left", "r74_left"),
   ("r80_right", "r74_right"),
   ("r80_row", "r74_row"),
   ("r80_value", "r74_value"),
   ("r81_value", "r88_value"),
   ("r81_z", "r88_z"),
   ("r82_value", "r89_value"),
   ("r82_z", "r89_z"),
   ("r83_value", "r98_value"),
   ("r83_z", "r90_z"),
   ("r84_col", "r91_col"),
   ("r84_group", "r91_group"),
   ("r84_lane", "r91_lane"),
   ("r84_left", "r91_left"),
   ("r84_right", "r91_right"),
   ("r84_row", "r91_row"),
   ("r84_value", "r91_value"),
   ("r87_col", "r80_col"),
   ("r87_group", "r80_group"),
   ("r87_lane", "r80_lane"),
   ("r87_left", "r80_left"),
   ("r87_right", "r80_right"),
   ("r87_row", "r80_row"),
   ("r87_value", "r80_value"),
   ("r88_value", "r81_value"),
   ("r88_z", "r81_z"),
   ("r89_value", "r82_value"),
   ("r89_z", "r82_z"),
   ("r90_col", "r98_col"),
   ("r90_group", "r98_group"),
   ("r90_lane", "r98_lane"),
   ("r90_left", "r98_left"),
   ("r90_right", "r98_right"),
   ("r90_row", "r98_row"),
   ("r90_value", "r83_value"),
   ("r90_z", "r83_z"),
   ("r91_col", "r84_col"),
   ("r91_group", "r84_group"),
   ("r91_lane", "r84_lane"),
   ("r91_left", "r84_left"),
   ("r91_right", "r84_right"),
   ("r91_row", "r84_row"),
   ("r91_value", "r84_value"),
   ("r98_col", "r90_col"),
   ("r98_group", "r90_group"),
   ("r98_lane", "r90_lane"),
   ("r98_left", "r90_left"),
   ("r98_right", "r90_right"),
   ("r98_row", "r90_row"),
   ("r98_value", "r90_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vmul_21", "candidate_vmul_23"),
   ("candidate_vmul_22", "candidate_vmul_21"),
   ("candidate_vmul_23", "candidate_vmul_22"),
   ("candidate_vslice_backward", "candidate_vslice_backward_2"),
   ("candidate_vslice_backward_1", "candidate_vslice_backward"),
   ("candidate_vslice_backward_2", "candidate_vslice_backward_1"),
   ("candidate_vto_copy_21", "candidate_vto_copy_30"),
   ("candidate_vto_copy_23", "candidate_vto_copy_21"),
   ("candidate_vto_copy_24", "candidate_vto_copy_27"),
   ("candidate_vto_copy_26", "candidate_vto_copy_23"),
   ("candidate_vto_copy_27", "candidate_vto_copy_24"),
   ("candidate_vto_copy_28", "candidate_vto_copy_32"),
   ("candidate_vto_copy_30", "candidate_vto_copy_26"),
   ("candidate_vto_copy_32", "candidate_vto_copy_28")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_sink_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_11", "candidate_vbmm_6", "candidate_vbmm_8", "candidate_vbmm_9",
   "candidate_vmm_4", "candidate_vmul_22", "candidate_vmul_23", "candidate_vslice_backward_1",
   "candidate_vslice_backward_2", "candidate_vto_copy_23", "candidate_vto_copy_26", "candidate_vto_copy_27",
   "candidate_vto_copy_30", "candidate_vto_copy_32"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateValueSource
