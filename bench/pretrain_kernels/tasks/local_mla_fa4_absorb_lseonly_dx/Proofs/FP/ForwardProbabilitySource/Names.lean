import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardProbabilitySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r74_lane", "r77_lane"),
   ("r74_maximum", "r77_maximum"),
   ("r74_row_values", "r77_row_values"),
   ("r74_total", "r77_total"),
   ("r74_value", "r77_value"),
   ("r74_weights", "r77_weights"),
   ("r74_z", "r77_z"),
   ("r75_value", "r78_value"),
   ("r75_z", "r78_z"),
   ("r77_lane", "r74_lane"),
   ("r77_maximum", "r74_maximum"),
   ("r77_row_values", "r74_row_values"),
   ("r77_total", "r74_total"),
   ("r77_value", "r74_value"),
   ("r77_weights", "r74_weights"),
   ("r77_z", "r74_z"),
   ("r78_value", "r75_value"),
   ("r78_z", "r75_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vmasked_fill_2", "candidate_vmasked_fill_4"),
   ("candidate_vmasked_fill_3", "candidate_vmasked_fill_5"),
   ("candidate_vmasked_fill_4", "candidate_vmasked_fill_2"),
   ("candidate_vmasked_fill_5", "candidate_vmasked_fill_3"),
   ("candidate_vsoftmax", "candidate_vsoftmax_2"),
   ("candidate_vsoftmax_1", "candidate_vsoftmax_3"),
   ("candidate_vsoftmax_2", "candidate_vsoftmax"),
   ("candidate_vsoftmax_3", "candidate_vsoftmax_1"),
   ("candidate_vto_copy_24", "candidate_vto_copy_32"),
   ("candidate_vto_copy_29", "candidate_vto_copy_35"),
   ("candidate_vto_copy_32", "candidate_vto_copy_24"),
   ("candidate_vto_copy_35", "candidate_vto_copy_29")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_dx.WitnessBounds.bounds
abbrev limits := local_mla_fa4_absorb_fwd.WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vsoftmax_2", "candidate_vsoftmax_3",
   "candidate_vto_copy_32", "candidate_vto_copy_35"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardProbabilitySource
