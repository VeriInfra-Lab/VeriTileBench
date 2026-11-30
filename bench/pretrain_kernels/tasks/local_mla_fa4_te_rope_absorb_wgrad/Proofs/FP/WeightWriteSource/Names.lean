import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightWriteSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r126_value", "r135_value"),
   ("r126_z", "r135_z"),
   ("r127_value", "r136_value"),
   ("r127_z", "r136_z"),
   ("r128_col", "r137_col"),
   ("r128_group", "r137_group"),
   ("r128_lane", "r137_lane"),
   ("r128_left", "r137_left"),
   ("r128_right", "r137_right"),
   ("r128_row", "r137_row"),
   ("r128_value", "r137_value"),
   ("r129_col", "r138_col"),
   ("r129_group", "r138_group"),
   ("r129_lane", "r138_lane"),
   ("r129_left", "r138_left"),
   ("r129_right", "r138_right"),
   ("r129_row", "r138_row"),
   ("r129_value", "r138_value"),
   ("r130_value", "r139_value"),
   ("r130_z", "r139_z"),
   ("r135_value", "r126_value"),
   ("r135_z", "r126_z"),
   ("r136_value", "r127_value"),
   ("r136_z", "r127_z"),
   ("r137_col", "r128_col"),
   ("r137_group", "r128_group"),
   ("r137_lane", "r128_lane"),
   ("r137_left", "r128_left"),
   ("r137_right", "r128_right"),
   ("r137_row", "r128_row"),
   ("r137_value", "r128_value"),
   ("r138_col", "r129_col"),
   ("r138_group", "r129_group"),
   ("r138_lane", "r129_lane"),
   ("r138_left", "r129_left"),
   ("r138_right", "r129_right"),
   ("r138_row", "r129_row"),
   ("r138_value", "r129_value"),
   ("r139_value", "r130_value"),
   ("r139_z", "r130_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_22", "candidate_vbmm_24"),
   ("candidate_vbmm_23", "candidate_vbmm_25"),
   ("candidate_vbmm_24", "candidate_vbmm_22"),
   ("candidate_vbmm_25", "candidate_vbmm_23"),
   ("candidate_vto_copy_20", "candidate_vto_copy_24"),
   ("candidate_vto_copy_24", "candidate_vto_copy_20"),
   ("candidate_vto_copy_43", "candidate_vto_copy_51"),
   ("candidate_vto_copy_44", "candidate_vto_copy_52"),
   ("candidate_vto_copy_51", "candidate_vto_copy_59"),
   ("candidate_vto_copy_52", "candidate_vto_copy_60"),
   ("candidate_vto_copy_59", "candidate_vto_copy_43"),
   ("candidate_vto_copy_60", "candidate_vto_copy_44")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_22", "candidate_vbmm_23", "candidate_vcat_10", "candidate_vcat_8",
   "candidate_vcat_9", "candidate_vto_copy_20", "candidate_vto_copy_43", "candidate_vto_copy_44",
   "candidate_vto_copy_51", "candidate_vto_copy_52", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.WeightWriteSource
