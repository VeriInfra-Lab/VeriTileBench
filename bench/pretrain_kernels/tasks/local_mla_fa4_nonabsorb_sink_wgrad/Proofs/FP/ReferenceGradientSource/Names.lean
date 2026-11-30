import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r62_col", "r63_col"),
   ("r62_lane", "r63_lane"),
   ("r62_left", "r63_left"),
   ("r62_right", "r63_right"),
   ("r62_row", "r63_row"),
   ("r62_value", "r63_value"),
   ("r63_col", "r65_col"),
   ("r63_group", "r65_group"),
   ("r63_lane", "r65_lane"),
   ("r63_left", "r65_left"),
   ("r63_right", "r65_right"),
   ("r63_row", "r65_row"),
   ("r63_value", "r65_value"),
   ("r64_value", "r66_value"),
   ("r64_z", "r66_z"),
   ("r65_col", "r62_col"),
   ("r65_group", "r63_group"),
   ("r65_lane", "r62_lane"),
   ("r65_left", "r62_left"),
   ("r65_right", "r62_right"),
   ("r65_row", "r62_row"),
   ("r65_value", "r67_value"),
   ("r65_z", "r67_z"),
   ("r66_value", "r64_value"),
   ("r66_z", "r64_z"),
   ("r67_value", "r62_value"),
   ("r67_z", "r65_z")]

private def regionStrings : List (String × String) :=
  [("vbmm_2", "vbmm_3"),
   ("vbmm_3", "vbmm_2")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_sink_dsink.SourceLayout.original
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input1", "vbmm_2", "vmm_3", "vmm_5",
   "vslice_backward", "vto_copy_25", "vto_copy_6"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource
