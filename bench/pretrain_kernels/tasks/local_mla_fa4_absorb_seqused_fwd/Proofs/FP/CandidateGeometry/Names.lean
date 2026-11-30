import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateGeometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) := []

private def regionStrings : List (String × String) :=
  [("candidate_vcat", "vcat"),
   ("candidate_vcat_1", "vcat_1"),
   ("candidate_vcos", "vcos"),
   ("candidate_vdiv", "vdiv"),
   ("candidate_vindex", "vindex"),
   ("candidate_vindex_1", "vindex_1"),
   ("candidate_vmul_7", "vmul_7"),
   ("candidate_vmul_8", "vmul_8"),
   ("candidate_vpow_1", "vpow_1"),
   ("candidate_vreciprocal", "vreciprocal"),
   ("candidate_vsin", "vsin"),
   ("candidate_vto_copy_14", "vto_copy_14"),
   ("candidate_vto_copy_15", "vto_copy_15"),
   ("vcat", "candidate_vcat"),
   ("vcat_1", "candidate_vcat_1"),
   ("vcos", "candidate_vcos"),
   ("vdiv", "candidate_vdiv"),
   ("vindex", "candidate_vindex"),
   ("vindex_1", "candidate_vindex_1"),
   ("vmul_7", "candidate_vmul_7"),
   ("vmul_8", "candidate_vmul_8"),
   ("vpow_1", "candidate_vpow_1"),
   ("vreciprocal", "candidate_vreciprocal"),
   ("vsin", "candidate_vsin"),
   ("vto_copy_14", "candidate_vto_copy_14"),
   ("vto_copy_15", "candidate_vto_copy_15")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_seqused_fwd.Kernels.original.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_seqused_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["vcat", "vcat_1", "vcos", "vdiv",
   "vindex", "vindex_1", "vmul_7", "vmul_8",
   "vpow_1", "vreciprocal", "vsin", "vto_copy_14",
   "vto_copy_15"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateGeometry
