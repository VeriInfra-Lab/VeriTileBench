import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateDotSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r73_col", "r77_col"),
   ("r73_lane", "r77_lane"),
   ("r73_left", "r77_left"),
   ("r73_right", "r77_right"),
   ("r73_row", "r77_row"),
   ("r73_value", "r77_value"),
   ("r75_col", "r78_col"),
   ("r75_group", "r78_group"),
   ("r75_lane", "r78_lane"),
   ("r75_left", "r78_left"),
   ("r75_right", "r78_right"),
   ("r75_row", "r78_row"),
   ("r75_value", "r78_value"),
   ("r77_col", "r73_col"),
   ("r77_lane", "r73_lane"),
   ("r77_left", "r73_left"),
   ("r77_right", "r73_right"),
   ("r77_row", "r73_row"),
   ("r77_value", "r73_value"),
   ("r78_col", "r75_col"),
   ("r78_group", "r75_group"),
   ("r78_lane", "r75_lane"),
   ("r78_left", "r75_left"),
   ("r78_right", "r75_right"),
   ("r78_row", "r75_row"),
   ("r78_value", "r75_value"),
   ("r84_col", "r85_col"),
   ("r84_group", "r85_group"),
   ("r84_lane", "r85_lane"),
   ("r84_left", "r85_left"),
   ("r84_right", "r85_right"),
   ("r84_row", "r85_row"),
   ("r84_value", "r85_value"),
   ("r85_col", "r84_col"),
   ("r85_group", "r84_group"),
   ("r85_lane", "r84_lane"),
   ("r85_left", "r84_left"),
   ("r85_right", "r84_right"),
   ("r85_row", "r84_row"),
   ("r85_value", "r84_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_10", "candidate_vbmm_6"),
   ("candidate_vbmm_6", "candidate_vbmm_7"),
   ("candidate_vbmm_7", "candidate_vbmm_10")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vmm_4",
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.CandidateDotSource
