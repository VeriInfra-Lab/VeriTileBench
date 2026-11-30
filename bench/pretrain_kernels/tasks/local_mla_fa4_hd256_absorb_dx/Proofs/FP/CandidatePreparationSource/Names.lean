import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidatePreparationSource

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_hd256_absorb_wgrad
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000

private def registers : List (RegName × RegName) :=
  [("r14_value", "r15_value"),
   ("r14_z", "r15_z"),
   ("r15_value", "r19_value"),
   ("r15_z", "r19_z"),
   ("r19_value", "r14_value"),
   ("r19_z", "r14_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd", "vadd"),
   ("candidate_vadd_1", "vadd_1"),
   ("candidate_vmul", "vmul"),
   ("candidate_vmul_1", "vmul_1"),
   ("candidate_vmul_2", "vmul_2"),
   ("candidate_vmul_3", "vmul_3"),
   ("candidate_vmul_4", "vmul_4"),
   ("candidate_vmul_5", "vmul_5"),
   ("candidate_vmul_6", "vmul_6"),
   ("candidate_vto_copy", "vto_copy"),
   ("candidate_vto_copy_1", "vto_copy_1"),
   ("candidate_vto_copy_5", "vto_copy_18"),
   ("candidate_vto_copy_2", "vto_copy_2"),
   ("candidate_vto_copy_3", "vto_copy_3"),
   ("candidate_vto_copy_4", "vto_copy_4"),
   ("candidate_vto_copy_6", "vto_copy_6"),
   ("vadd", "candidate_vadd"),
   ("vadd_1", "candidate_vadd_1"),
   ("vmul", "candidate_vmul"),
   ("vmul_1", "candidate_vmul_1"),
   ("vmul_2", "candidate_vmul_2"),
   ("vmul_3", "candidate_vmul_3"),
   ("vmul_4", "candidate_vmul_4"),
   ("vmul_5", "candidate_vmul_5"),
   ("vmul_6", "candidate_vmul_6"),
   ("vto_copy", "candidate_vto_copy"),
   ("vto_copy_1", "candidate_vto_copy_1"),
   ("vto_copy_18", "candidate_vto_copy_5"),
   ("vto_copy_2", "candidate_vto_copy_2"),
   ("vto_copy_3", "candidate_vto_copy_3"),
   ("vto_copy_4", "candidate_vto_copy_4"),
   ("vto_copy_6", "candidate_vto_copy_6")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map fun pair => (⟨pair.1⟩, ⟨pair.2⟩)

def names : Renaming :=
  ⟨RenamingTable.equivalence registers (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
abbrev limits := ExactPortBounds.bounds (IO.FP.io Word)
abbrev donorBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6", "vadd",
   "vadd_1", "vmul", "vmul_1", "vmul_2",
   "vmul_3", "vmul_4", "vmul_5", "vmul_6",
   "vto_copy", "vto_copy_1", "vto_copy_18", "vto_copy_2",
   "vto_copy_3", "vto_copy_4", "vto_copy_6"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r member)

theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

attribute [local irreducible] relabel in
theorem transfer (M : Algebra Word) (a b : List ComputeStmt) (s t : State Word)
    (binding : ProgramCorrespondence names a b)
    (bounded : Transfers M former (sourceBounds names limits) a)
    (old : Trace M former a (relabel names.symm s) t) :
    Trace M limits b s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) a bounded _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidatePreparationSource
