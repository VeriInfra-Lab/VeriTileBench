import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.ReferenceFull

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) := []

private def regionStrings : List (String × String) := []

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_seqused_fwd.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_seqused_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "out", "parameter0", "parameter1",
   "parameter2", "parameter3", "parameter4", "parameter5",
   "parameter6", "vadd", "vadd_1", "vadd_2",
   "vadd_3", "vadd_4", "vadd_5", "vadd_6",
   "vbitwise_and", "vbmm", "vbmm_1", "vcat",
   "vcat_1", "vcat_2", "vcat_4", "vcat_5",
   "vcat_6", "vcat_7", "vcat_8", "vcos",
   "vcumsum_1", "vdiv", "veq", "vindex",
   "vindex_1", "vindex_2", "vmean", "vmean_1",
   "vmm", "vmm_1", "vmm_2", "vmm_3",
   "vmm_4", "vmul", "vmul_1", "vmul_10",
   "vmul_11", "vmul_12", "vmul_13", "vmul_14",
   "vmul_15", "vmul_16", "vmul_17", "vmul_18",
   "vmul_19", "vmul_2", "vmul_20", "vmul_21",
   "vmul_3", "vmul_4", "vmul_5", "vmul_6",
   "vmul_7", "vmul_8", "vmul_9", "vne",
   "vpow_1", "vpow_2", "vpow_3", "vreciprocal",
   "vrsqrt", "vrsqrt_1", "vsin", "vsoftmax",
   "vsub", "vsub_1", "vsub_13", "vsub_14",
   "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_15",
   "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20",
   "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_3",
   "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtril",
   "vwhere"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.ReferenceFull
