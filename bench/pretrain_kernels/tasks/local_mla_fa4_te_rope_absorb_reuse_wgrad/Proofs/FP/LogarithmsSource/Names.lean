import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.LogarithmsSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r65_lane", "r74_lane"),
   ("r65_maximum", "r74_maximum"),
   ("r65_row_values", "r74_row_values"),
   ("r65_total", "r74_total"),
   ("r65_value", "r74_value"),
   ("r65_weights", "r74_weights"),
   ("r65_z", "r74_z"),
   ("r74_lane", "r65_lane"),
   ("r74_maximum", "r65_maximum"),
   ("r74_row_values", "r65_row_values"),
   ("r74_total", "r65_total"),
   ("r74_value", "r65_value"),
   ("r74_weights", "r65_weights"),
   ("r74_z", "r65_z"),
   ("r81_lane", "r90_lane"),
   ("r81_maximum", "r90_maximum"),
   ("r81_row_values", "r90_row_values"),
   ("r81_total", "r90_total"),
   ("r81_value", "r90_value"),
   ("r81_weights", "r90_weights"),
   ("r81_z", "r90_z"),
   ("r82_value", "r91_value"),
   ("r82_z", "r91_z"),
   ("r83_value", "r92_value"),
   ("r83_z", "r92_z"),
   ("r84_col", "r93_col"),
   ("r84_group", "r93_group"),
   ("r84_lane", "r93_lane"),
   ("r84_left", "r93_left"),
   ("r84_right", "r93_right"),
   ("r84_row", "r93_row"),
   ("r84_value", "r93_value"),
   ("r90_lane", "r81_lane"),
   ("r90_maximum", "r81_maximum"),
   ("r90_row_values", "r81_row_values"),
   ("r90_total", "r81_total"),
   ("r90_value", "r81_value"),
   ("r90_weights", "r81_weights"),
   ("r90_z", "r81_z"),
   ("r91_value", "r82_value"),
   ("r91_z", "r82_z"),
   ("r92_value", "r83_value"),
   ("r92_z", "r83_z"),
   ("r93_col", "r84_col"),
   ("r93_group", "r84_group"),
   ("r93_lane", "r84_lane"),
   ("r93_left", "r84_left"),
   ("r93_right", "r84_right"),
   ("r93_row", "r84_row"),
   ("r93_value", "r84_value")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_3", "candidate_vbmm_5"),
   ("candidate_vbmm_5", "candidate_vbmm_3"),
   ("candidate_vto_copy_20", "candidate_vto_copy_5"),
   ("candidate_vto_copy_5", "candidate_vto_copy_20")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_reuse_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_reuse_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_3", "candidate_vcat_2", "candidate_vcat_3", "candidate_vlogsumexp",
   "candidate_vlogsumexp_1", "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmm_4",
   "candidate_vmm_6", "candidate_vto_copy_5"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.LogarithmsSource
