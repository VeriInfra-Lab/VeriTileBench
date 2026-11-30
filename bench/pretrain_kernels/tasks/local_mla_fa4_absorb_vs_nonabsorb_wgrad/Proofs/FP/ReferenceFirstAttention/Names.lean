import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.ReferenceFirstAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) := []

private def regionStrings : List (String × String) :=
  [("candidate_vadd_6", "vadd_6"),
   ("candidate_vbmm", "vbmm"),
   ("candidate_vbmm_2", "vbmm_2"),
   ("candidate_vcat", "vcat"),
   ("candidate_vcat_1", "vcat_1"),
   ("candidate_vcat_2", "vcat_2"),
   ("candidate_vcat_3", "vcat_3"),
   ("candidate_vgt", "vgt"),
   ("candidate_vmasked_fill_2", "vmasked_fill_2"),
   ("candidate_vmm_1", "vmm_1"),
   ("candidate_vmul_19", "vmul_19"),
   ("candidate_vsub_2", "vsub_2"),
   ("candidate_vto_copy_20", "vto_copy_21"),
   ("candidate_vto_copy_21", "vto_copy_22"),
   ("vadd_6", "candidate_vadd_6"),
   ("vbmm", "candidate_vbmm"),
   ("vbmm_2", "candidate_vbmm_2"),
   ("vcat", "candidate_vcat"),
   ("vcat_1", "candidate_vcat_1"),
   ("vcat_2", "candidate_vcat_2"),
   ("vcat_3", "candidate_vcat_3"),
   ("vgt", "candidate_vgt"),
   ("vmasked_fill_2", "candidate_vmasked_fill_2"),
   ("vmm_1", "candidate_vmm_1"),
   ("vmul_19", "candidate_vmul_19"),
   ("vsub_2", "candidate_vsub_2"),
   ("vto_copy_21", "candidate_vto_copy_20"),
   ("vto_copy_22", "candidate_vto_copy_21")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_6", "candidate_vbmm", "candidate_vbmm_2", "candidate_vcat",
   "candidate_vcat_1", "candidate_vcat_2", "candidate_vcat_3", "candidate_vgt",
   "candidate_vmasked_fill_2", "candidate_vmm_1", "candidate_vmul_19", "candidate_vsub_2",
   "candidate_vto_copy_20", "candidate_vto_copy_21"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.ReferenceFirstAttention
