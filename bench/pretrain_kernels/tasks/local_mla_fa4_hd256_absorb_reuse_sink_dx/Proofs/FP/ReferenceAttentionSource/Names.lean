import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r15_value", "r16_value"),
   ("r15_z", "r16_z"),
   ("r16_value", "r17_value"),
   ("r16_z", "r17_z"),
   ("r17_value", "r18_value"),
   ("r17_z", "r18_z"),
   ("r18_value", "r19_value"),
   ("r18_z", "r19_z"),
   ("r19_value", "r15_value"),
   ("r19_z", "r15_z")]

private def regionStrings : List (String × String) :=
  [("vto_copy_18", "vto_copy_5"),
   ("vto_copy_19", "vto_copy_18"),
   ("vto_copy_20", "vto_copy_19"),
   ("vto_copy_21", "vto_copy_20"),
   ("vto_copy_22", "vto_copy_21"),
   ("vto_copy_23", "vto_copy_22"),
   ("vto_copy_24", "vto_copy_23"),
   ("vto_copy_25", "vto_copy_24"),
   ("vto_copy_26", "vto_copy_25"),
   ("vto_copy_5", "vto_copy_26")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "input1", "parameter7", "vadd_2",
   "vadd_3", "vadd_4", "vadd_5", "vadd_6",
   "vbmm", "vbmm_2", "vbmm_3", "vbmm_4",
   "vcat", "vcat_1", "vcat_2", "vcat_3",
   "vcat_4", "vmasked_fill", "vmean", "vmean_1",
   "vmm", "vmm_1", "vmm_2", "vmm_3",
   "vmm_5", "vmul_10", "vmul_11", "vmul_12",
   "vmul_13", "vmul_14", "vmul_15", "vmul_16",
   "vmul_17", "vmul_18", "vmul_19", "vmul_20",
   "vmul_21", "vmul_7", "vmul_8", "vmul_9",
   "vpow_1", "vpow_2", "vrsqrt", "vrsqrt_1",
   "vslice_backward", "vsoftmax", "vsoftmax_backward_data", "vsub",
   "vsub_1", "vto_copy", "vto_copy_1", "vto_copy_14",
   "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20",
   "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_24",
   "vto_copy_25", "vto_copy_26", "vto_copy_3", "vto_copy_4",
   "vto_copy_6", "vtriu"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource
