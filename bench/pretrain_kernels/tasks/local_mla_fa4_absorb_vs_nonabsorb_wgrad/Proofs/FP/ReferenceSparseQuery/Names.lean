import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.ReferenceSparseQuery

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) := []

private def regionStrings : List (String × String) :=
  [("candidate_vadd", "vadd"),
   ("candidate_vadd_1", "vadd_1"),
   ("candidate_vadd_2", "vadd_2"),
   ("candidate_vadd_3", "vadd_3"),
   ("candidate_vadd_4", "vadd_4"),
   ("candidate_vadd_5", "vadd_5"),
   ("candidate_vcat", "vcat"),
   ("candidate_vcat_1", "vcat_1"),
   ("candidate_vmean", "vmean"),
   ("candidate_vmean_1", "vmean_1"),
   ("candidate_vmm", "vmm"),
   ("candidate_vmm_1", "vmm_1"),
   ("candidate_vmm_2", "vmm_2"),
   ("candidate_vmul", "vmul"),
   ("candidate_vmul_1", "vmul_1"),
   ("candidate_vmul_10", "vmul_10"),
   ("candidate_vmul_11", "vmul_11"),
   ("candidate_vmul_12", "vmul_12"),
   ("candidate_vmul_13", "vmul_13"),
   ("candidate_vmul_14", "vmul_14"),
   ("candidate_vmul_15", "vmul_15"),
   ("candidate_vmul_16", "vmul_16"),
   ("candidate_vmul_17", "vmul_17"),
   ("candidate_vmul_18", "vmul_18"),
   ("candidate_vmul_2", "vmul_2"),
   ("candidate_vmul_3", "vmul_3"),
   ("candidate_vmul_4", "vmul_4"),
   ("candidate_vmul_5", "vmul_5"),
   ("candidate_vmul_6", "vmul_6"),
   ("candidate_vmul_7", "vmul_7"),
   ("candidate_vmul_8", "vmul_8"),
   ("candidate_vmul_9", "vmul_9"),
   ("candidate_vpow_1", "vpow_1"),
   ("candidate_vpow_2", "vpow_2"),
   ("candidate_vrsqrt", "vrsqrt"),
   ("candidate_vrsqrt_1", "vrsqrt_1"),
   ("candidate_vsub", "vsub"),
   ("candidate_vsub_1", "vsub_1"),
   ("candidate_vto_copy", "vto_copy"),
   ("candidate_vto_copy_1", "vto_copy_1"),
   ("candidate_vto_copy_16", "vto_copy_16"),
   ("candidate_vto_copy_17", "vto_copy_17"),
   ("candidate_vto_copy_18", "vto_copy_18"),
   ("candidate_vto_copy_19", "vto_copy_19"),
   ("candidate_vto_copy_2", "vto_copy_2"),
   ("candidate_vto_copy_20", "vto_copy_20"),
   ("candidate_vto_copy_3", "vto_copy_3"),
   ("candidate_vto_copy_4", "vto_copy_4"),
   ("candidate_vto_copy_6", "vto_copy_6"),
   ("vadd", "candidate_vadd"),
   ("vadd_1", "candidate_vadd_1"),
   ("vadd_2", "candidate_vadd_2"),
   ("vadd_3", "candidate_vadd_3"),
   ("vadd_4", "candidate_vadd_4"),
   ("vadd_5", "candidate_vadd_5"),
   ("vcat", "candidate_vcat"),
   ("vcat_1", "candidate_vcat_1"),
   ("vmean", "candidate_vmean"),
   ("vmean_1", "candidate_vmean_1"),
   ("vmm", "candidate_vmm"),
   ("vmm_1", "candidate_vmm_1"),
   ("vmm_2", "candidate_vmm_2"),
   ("vmul", "candidate_vmul"),
   ("vmul_1", "candidate_vmul_1"),
   ("vmul_10", "candidate_vmul_10"),
   ("vmul_11", "candidate_vmul_11"),
   ("vmul_12", "candidate_vmul_12"),
   ("vmul_13", "candidate_vmul_13"),
   ("vmul_14", "candidate_vmul_14"),
   ("vmul_15", "candidate_vmul_15"),
   ("vmul_16", "candidate_vmul_16"),
   ("vmul_17", "candidate_vmul_17"),
   ("vmul_18", "candidate_vmul_18"),
   ("vmul_2", "candidate_vmul_2"),
   ("vmul_3", "candidate_vmul_3"),
   ("vmul_4", "candidate_vmul_4"),
   ("vmul_5", "candidate_vmul_5"),
   ("vmul_6", "candidate_vmul_6"),
   ("vmul_7", "candidate_vmul_7"),
   ("vmul_8", "candidate_vmul_8"),
   ("vmul_9", "candidate_vmul_9"),
   ("vpow_1", "candidate_vpow_1"),
   ("vpow_2", "candidate_vpow_2"),
   ("vrsqrt", "candidate_vrsqrt"),
   ("vrsqrt_1", "candidate_vrsqrt_1"),
   ("vsub", "candidate_vsub"),
   ("vsub_1", "candidate_vsub_1"),
   ("vto_copy", "candidate_vto_copy"),
   ("vto_copy_1", "candidate_vto_copy_1"),
   ("vto_copy_16", "candidate_vto_copy_16"),
   ("vto_copy_17", "candidate_vto_copy_17"),
   ("vto_copy_18", "candidate_vto_copy_18"),
   ("vto_copy_19", "candidate_vto_copy_19"),
   ("vto_copy_2", "candidate_vto_copy_2"),
   ("vto_copy_20", "candidate_vto_copy_20"),
   ("vto_copy_3", "candidate_vto_copy_3"),
   ("vto_copy_4", "candidate_vto_copy_4"),
   ("vto_copy_6", "candidate_vto_copy_6")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3",
   "candidate_vadd_4", "candidate_vadd_5", "candidate_vcat", "candidate_vcat_1",
   "candidate_vmean", "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1",
   "candidate_vmm_2", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10",
   "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14",
   "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18",
   "candidate_vmul_2", "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5",
   "candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9",
   "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vsub", "candidate_vsub_1", "candidate_vto_copy", "candidate_vto_copy_1",
   "candidate_vto_copy_16", "candidate_vto_copy_17", "candidate_vto_copy_18", "candidate_vto_copy_19",
   "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_3", "candidate_vto_copy_4",
   "candidate_vto_copy_6", "input0", "parameter0", "parameter1",
   "parameter2", "parameter3", "parameter4", "parameter5",
   "parameter6"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.ReferenceSparseQuery
