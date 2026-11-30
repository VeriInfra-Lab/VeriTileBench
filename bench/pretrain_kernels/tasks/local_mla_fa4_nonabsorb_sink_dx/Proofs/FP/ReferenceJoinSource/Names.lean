import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceJoinSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r90_value"),
   ("r100_z", "r90_z"),
   ("r101_value", "r91_value"),
   ("r101_z", "r91_z"),
   ("r102_value", "r92_value"),
   ("r102_z", "r92_z"),
   ("r103_value", "r93_value"),
   ("r103_z", "r93_z"),
   ("r104_value", "r94_value"),
   ("r104_z", "r94_z"),
   ("r105_value", "r95_value"),
   ("r105_z", "r95_z"),
   ("r87_value", "r97_value"),
   ("r87_z", "r97_z"),
   ("r88_value", "r98_value"),
   ("r88_z", "r98_z"),
   ("r89_value", "r99_value"),
   ("r89_z", "r99_z"),
   ("r90_value", "r100_value"),
   ("r90_z", "r100_z"),
   ("r91_value", "r101_value"),
   ("r91_z", "r101_z"),
   ("r92_value", "r102_value"),
   ("r92_z", "r102_z"),
   ("r93_value", "r103_value"),
   ("r93_z", "r103_z"),
   ("r94_value", "r104_value"),
   ("r94_z", "r104_z"),
   ("r95_value", "r105_value"),
   ("r95_z", "r105_z"),
   ("r97_value", "r87_value"),
   ("r97_z", "r87_z"),
   ("r98_value", "r88_value"),
   ("r98_z", "r88_z"),
   ("r99_value", "r89_value"),
   ("r99_z", "r89_z")]

private def regionStrings : List (String × String) :=
  [("vbmm_2", "vbmm_6"),
   ("vbmm_4", "vbmm_2"),
   ("vbmm_5", "vbmm_7"),
   ("vbmm_6", "vbmm_4"),
   ("vbmm_7", "vbmm_5"),
   ("vcat_5", "vcat_7"),
   ("vcat_6", "vcat_5"),
   ("vcat_7", "vcat_6"),
   ("vmul_26", "vmul_31"),
   ("vmul_29", "vmul_34"),
   ("vmul_31", "vmul_26"),
   ("vmul_34", "vmul_29"),
   ("vslice_backward", "vslice_backward_1"),
   ("vslice_backward_1", "vslice_backward_2"),
   ("vslice_backward_2", "vslice_backward_3"),
   ("vslice_backward_3", "vslice_backward_4"),
   ("vslice_backward_4", "vslice_backward")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["vadd_10", "vadd_11", "vadd_12", "vadd_7",
   "vadd_8", "vadd_9", "vbmm_4", "vbmm_6",
   "vbmm_7", "vcat_6", "vcat_7", "vmul_31",
   "vmul_34", "vslice_backward", "vslice_backward_1", "vslice_backward_2",
   "vslice_backward_3"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceJoinSource
