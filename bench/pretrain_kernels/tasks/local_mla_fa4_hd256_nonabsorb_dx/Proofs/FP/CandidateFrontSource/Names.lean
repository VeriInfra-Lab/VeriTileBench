import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateFrontSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r63_value", "r73_value"),
   ("r63_z", "r65_z"),
   ("r64_value", "r63_value"),
   ("r64_z", "r63_z"),
   ("r65_col", "r66_col"),
   ("r65_group", "r66_group"),
   ("r65_lane", "r66_lane"),
   ("r65_left", "r66_left"),
   ("r65_right", "r66_right"),
   ("r65_row", "r66_row"),
   ("r65_value", "r64_value"),
   ("r65_z", "r64_z"),
   ("r66_col", "r65_col"),
   ("r66_group", "r65_group"),
   ("r66_lane", "r65_lane"),
   ("r66_left", "r65_left"),
   ("r66_right", "r65_right"),
   ("r66_row", "r65_row"),
   ("r66_value", "r65_value"),
   ("r66_z", "r73_z"),
   ("r67_value", "r66_value"),
   ("r67_z", "r66_z"),
   ("r68_value", "r67_value"),
   ("r68_z", "r67_z"),
   ("r69_value", "r68_value"),
   ("r69_z", "r68_z"),
   ("r70_value", "r69_value"),
   ("r70_z", "r69_z"),
   ("r71_lane", "r72_lane"),
   ("r71_maximum", "r72_maximum"),
   ("r71_row_values", "r72_row_values"),
   ("r71_total", "r72_total"),
   ("r71_value", "r70_value"),
   ("r71_weights", "r72_weights"),
   ("r71_z", "r70_z"),
   ("r72_lane", "r71_lane"),
   ("r72_maximum", "r71_maximum"),
   ("r72_row_values", "r71_row_values"),
   ("r72_total", "r71_total"),
   ("r72_value", "r71_value"),
   ("r72_weights", "r71_weights"),
   ("r72_z", "r71_z"),
   ("r73_value", "r72_value"),
   ("r73_z", "r72_z")]

private def regionStrings : List (String × String) := []

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_nonabsorb_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := VeriTile.Triton.FP.HD256NonAbsorbScore.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_7", "candidate_vbmm_4", "candidate_vcat_2", "candidate_vcat_3",
   "candidate_vgt_1", "candidate_vmasked_fill_3", "candidate_vmul_20", "candidate_vsoftmax_1",
   "candidate_vsub_3", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.CandidateFrontSource
