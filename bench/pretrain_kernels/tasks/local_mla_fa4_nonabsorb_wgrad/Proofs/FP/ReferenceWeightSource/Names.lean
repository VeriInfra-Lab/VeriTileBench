import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.ReferenceWeightSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r68_value", "r72_value"),
   ("r68_z", "r72_z"),
   ("r69_col", "r73_col"),
   ("r69_lane", "r73_lane"),
   ("r69_left", "r73_left"),
   ("r69_right", "r73_right"),
   ("r69_row", "r73_row"),
   ("r69_value", "r73_value"),
   ("r72_value", "r68_value"),
   ("r72_z", "r68_z"),
   ("r73_col", "r69_col"),
   ("r73_lane", "r69_lane"),
   ("r73_left", "r69_left"),
   ("r73_right", "r69_right"),
   ("r73_row", "r69_row"),
   ("r73_value", "r69_value")]

private def regionStrings : List (String × String) :=
  [("vcat_4", "vcat_5"),
   ("vcat_5", "vcat_4"),
   ("vto_copy_20", "vto_copy_22"),
   ("vto_copy_22", "vto_copy_20")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_nonabsorb_sink_wgrad.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_sink_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["out", "vbmm_2", "vbmm_4", "vcat_5",
   "vmm_6", "vto_copy_22"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.ReferenceWeightSource
