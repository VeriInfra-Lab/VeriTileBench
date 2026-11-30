import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.EarlierScatterSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r96_value"),
   ("r100_z", "r96_z"),
   ("r101_value", "r97_value"),
   ("r101_z", "r97_z"),
   ("r102_value", "r98_value"),
   ("r102_z", "r98_z"),
   ("r103_value", "r99_value"),
   ("r103_z", "r99_z"),
   ("r95_value", "r103_value"),
   ("r95_z", "r103_z"),
   ("r96_value", "r100_value"),
   ("r96_z", "r100_z"),
   ("r97_value", "r101_value"),
   ("r97_z", "r101_z"),
   ("r98_value", "r102_value"),
   ("r98_z", "r102_z"),
   ("r99_value", "r95_value"),
   ("r99_z", "r95_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_10", "candidate_vbmm_9"),
   ("candidate_vbmm_11", "candidate_vbmm_12"),
   ("candidate_vbmm_12", "candidate_vbmm_11"),
   ("candidate_vbmm_9", "candidate_vbmm_10"),
   ("candidate_vslice_backward", "candidate_vslice_backward_2"),
   ("candidate_vslice_backward_1", "candidate_vslice_backward"),
   ("candidate_vslice_backward_2", "candidate_vslice_backward_1"),
   ("candidate_vslice_backward_3", "candidate_vslice_backward_5"),
   ("candidate_vslice_backward_4", "candidate_vslice_backward_3"),
   ("candidate_vslice_backward_5", "candidate_vslice_backward_4"),
   ("candidate_vto_copy_30", "candidate_vto_copy_34"),
   ("candidate_vto_copy_34", "candidate_vto_copy_30")]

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
  ["candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm_11", "candidate_vbmm_9",
   "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_4", "candidate_vslice_backward_5",
   "candidate_vto_copy_34"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.EarlierScatterSource
