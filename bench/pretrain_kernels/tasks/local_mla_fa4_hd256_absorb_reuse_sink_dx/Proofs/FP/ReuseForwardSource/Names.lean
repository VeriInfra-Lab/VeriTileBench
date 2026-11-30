import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) := []

private def regions1 : List (RegionName × RegionName) :=
  [("candidate_vto_copy_14", "candidate_vto_copy_34"),
   ("candidate_vto_copy_34", "candidate_vto_copy_33"),
   ("candidate_vto_copy_33", "candidate_vto_copy_32"),
   ("candidate_vto_copy_32", "candidate_vto_copy_31"),
   ("candidate_vto_copy_31", "candidate_vto_copy_30"),
   ("candidate_vto_copy_30", "candidate_vto_copy_29"),
   ("candidate_vto_copy_29", "candidate_vto_copy_28"),
   ("candidate_vto_copy_28", "candidate_vto_copy_27"),
   ("candidate_vto_copy_27", "candidate_vto_copy_26"),
   ("candidate_vto_copy_26", "candidate_vto_copy_25"),
   ("candidate_vto_copy_25", "candidate_vto_copy_24"),
   ("candidate_vto_copy_24", "candidate_vto_copy_23"),
   ("candidate_vto_copy_23", "candidate_vto_copy_22"),
   ("candidate_vto_copy_22", "candidate_vto_copy_21"),
   ("candidate_vto_copy_21", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_19"),
   ("candidate_vto_copy_19", "candidate_vto_copy_18"),
   ("candidate_vto_copy_18", "candidate_vto_copy_14")]

private def regionNames1 : RegionName ≃ RegionName :=
  local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def regionNames : RegionName ≃ RegionName :=
  regionNames1

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), regionNames⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_reuse_sink_dsink.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_reuse_sink_dsink.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource
