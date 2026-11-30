import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceBridgeSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r68_col", "r72_col"),
   ("r68_group", "r72_group"),
   ("r68_lane", "r72_lane"),
   ("r68_left", "r72_left"),
   ("r68_right", "r72_right"),
   ("r68_row", "r72_row"),
   ("r68_value", "r72_value"),
   ("r69_lane", "r73_lane"),
   ("r69_value", "r73_value"),
   ("r69_z", "r73_z"),
   ("r70_value", "r74_value"),
   ("r70_z", "r74_z"),
   ("r71_value", "r75_value"),
   ("r71_z", "r75_z"),
   ("r72_col", "r68_col"),
   ("r72_group", "r68_group"),
   ("r72_lane", "r68_lane"),
   ("r72_left", "r68_left"),
   ("r72_right", "r68_right"),
   ("r72_row", "r68_row"),
   ("r72_value", "r76_value"),
   ("r72_z", "r76_z"),
   ("r73_lane", "r69_lane"),
   ("r73_value", "r77_value"),
   ("r73_z", "r77_z"),
   ("r74_value", "r78_value"),
   ("r74_z", "r78_z"),
   ("r75_value", "r79_value"),
   ("r75_z", "r79_z"),
   ("r76_value", "r80_value"),
   ("r76_z", "r80_z"),
   ("r77_value", "r81_value"),
   ("r77_z", "r81_z"),
   ("r78_value", "r82_value"),
   ("r78_z", "r82_z"),
   ("r79_value", "r83_value"),
   ("r79_z", "r83_z"),
   ("r80_value", "r84_value"),
   ("r80_z", "r84_z"),
   ("r81_value", "r85_value"),
   ("r81_z", "r85_z"),
   ("r82_value", "r86_value"),
   ("r82_z", "r86_z"),
   ("r83_value", "r71_value"),
   ("r83_z", "r71_z"),
   ("r84_value", "r68_value"),
   ("r84_z", "r72_z"),
   ("r85_value", "r69_value"),
   ("r85_z", "r69_z"),
   ("r86_value", "r70_value"),
   ("r86_z", "r70_z")]

private def regionStrings : List (String × String) :=
  [("vmul_20", "vmul_21"),
   ("vmul_21", "vmul_22"),
   ("vmul_22", "vmul_23"),
   ("vmul_23", "vmul_24"),
   ("vmul_24", "vmul_25"),
   ("vmul_25", "vmul_26"),
   ("vmul_26", "vmul_27"),
   ("vmul_27", "vmul_28"),
   ("vmul_28", "vmul_29"),
   ("vmul_29", "vmul_20")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_nonabsorb_dx.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["vadd_7", "vadd_8", "vadd_9", "vbmm_4",
   "vbmm_5", "vcat_3", "vmul_20", "vmul_21",
   "vmul_22", "vmul_23", "vmul_24", "vmul_25",
   "vmul_26", "vmul_27", "vmul_28", "vneg",
   "vneg_1", "vsum_1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceBridgeSource
