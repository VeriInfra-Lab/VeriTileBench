import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.LaterPlacementSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r81_col", "r90_col"),
   ("r81_group", "r90_group"),
   ("r81_lane", "r90_lane"),
   ("r81_left", "r90_left"),
   ("r81_right", "r90_right"),
   ("r81_row", "r90_row"),
   ("r81_value", "r90_value"),
   ("r82_value", "r91_value"),
   ("r82_z", "r91_z"),
   ("r83_value", "r92_value"),
   ("r83_z", "r92_z"),
   ("r84_value", "r93_value"),
   ("r84_z", "r93_z"),
   ("r85_value", "r94_value"),
   ("r85_z", "r94_z"),
   ("r86_value", "r95_value"),
   ("r86_z", "r95_z"),
   ("r90_col", "r81_col"),
   ("r90_group", "r81_group"),
   ("r90_lane", "r81_lane"),
   ("r90_left", "r81_left"),
   ("r90_right", "r81_right"),
   ("r90_row", "r81_row"),
   ("r90_value", "r81_value"),
   ("r91_value", "r82_value"),
   ("r91_z", "r82_z"),
   ("r92_value", "r83_value"),
   ("r92_z", "r83_z"),
   ("r93_value", "r84_value"),
   ("r93_z", "r84_z"),
   ("r94_value", "r85_value"),
   ("r94_z", "r85_z"),
   ("r95_value", "r86_value"),
   ("r95_z", "r86_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vbmm_10", "candidate_vbmm_8"),
   ("candidate_vbmm_11", "candidate_vbmm_9"),
   ("candidate_vbmm_6", "candidate_vbmm_10"),
   ("candidate_vbmm_8", "candidate_vbmm_6"),
   ("candidate_vbmm_9", "candidate_vbmm_11"),
   ("candidate_vmul_21", "candidate_vmul_25"),
   ("candidate_vmul_25", "candidate_vmul_21"),
   ("candidate_vto_copy_24", "candidate_vto_copy_32"),
   ("candidate_vto_copy_27", "candidate_vto_copy_35"),
   ("candidate_vto_copy_28", "candidate_vto_copy_36"),
   ("candidate_vto_copy_32", "candidate_vto_copy_24"),
   ("candidate_vto_copy_35", "candidate_vto_copy_27"),
   ("candidate_vto_copy_36", "candidate_vto_copy_28")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_8", "candidate_vmul_25",
   "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vto_copy_32",
   "candidate_vto_copy_35", "candidate_vto_copy_36"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.LaterPlacementSource
