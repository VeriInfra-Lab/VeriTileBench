import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.SavedQueryNorm

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r17_value", "r30_value"),
   ("r17_z", "r30_z"),
   ("r18_value", "r31_value"),
   ("r18_z", "r31_z"),
   ("r19_lane", "r32_lane"),
   ("r19_value", "r32_value"),
   ("r19_z", "r32_z"),
   ("r20_value", "r33_value"),
   ("r20_z", "r33_z"),
   ("r21_value", "r34_value"),
   ("r21_z", "r34_z"),
   ("r30_value", "r17_value"),
   ("r30_z", "r17_z"),
   ("r31_value", "r18_value"),
   ("r31_z", "r18_z"),
   ("r32_lane", "r19_lane"),
   ("r32_value", "r19_value"),
   ("r32_z", "r19_z"),
   ("r33_value", "r20_value"),
   ("r33_z", "r20_z"),
   ("r34_value", "r21_value"),
   ("r34_z", "r21_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_2", "candidate_vadd_3"),
   ("candidate_vadd_3", "candidate_vadd_2"),
   ("candidate_vpow_2", "candidate_vpow_3"),
   ("candidate_vpow_3", "candidate_vpow_2"),
   ("candidate_vto_copy_18", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_18")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_thd_absorb_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_3", "candidate_vmean", "candidate_vmm", "candidate_vpow_3",
   "candidate_vrsqrt", "candidate_vto_copy_20"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.SavedQueryNorm
