import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.OutputCastsSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r106_value", "r113_value"),
   ("r106_z", "r113_z"),
   ("r107_value", "r114_value"),
   ("r107_z", "r114_z"),
   ("r108_value", "r115_value"),
   ("r108_z", "r115_z"),
   ("r109_value", "r116_value"),
   ("r109_z", "r116_z"),
   ("r113_value", "r106_value"),
   ("r113_z", "r106_z"),
   ("r114_value", "r107_value"),
   ("r114_z", "r107_z"),
   ("r115_value", "r108_value"),
   ("r115_z", "r108_z"),
   ("r116_value", "r109_value"),
   ("r116_z", "r109_z"),
   ("r80_value", "r90_value"),
   ("r80_z", "r90_z"),
   ("r81_value", "r91_value"),
   ("r81_z", "r91_z"),
   ("r82_value", "r92_value"),
   ("r82_z", "r92_z"),
   ("r83_value", "r93_value"),
   ("r83_z", "r93_z"),
   ("r90_value", "r80_value"),
   ("r90_z", "r80_z"),
   ("r91_value", "r81_value"),
   ("r91_z", "r81_z"),
   ("r92_value", "r82_value"),
   ("r92_z", "r82_z"),
   ("r93_value", "r83_value"),
   ("r93_z", "r83_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vcat_3", "candidate_vcat_4"),
   ("candidate_vcat_4", "candidate_vcat_5"),
   ("candidate_vcat_5", "candidate_vcat_3"),
   ("candidate_vto_copy_31", "candidate_vto_copy_36"),
   ("candidate_vto_copy_32", "candidate_vto_copy_37"),
   ("candidate_vto_copy_33", "candidate_vto_copy_38"),
   ("candidate_vto_copy_34", "candidate_vto_copy_44"),
   ("candidate_vto_copy_36", "candidate_vto_copy_31"),
   ("candidate_vto_copy_37", "candidate_vto_copy_32"),
   ("candidate_vto_copy_38", "candidate_vto_copy_33"),
   ("candidate_vto_copy_39", "candidate_vto_copy_34"),
   ("candidate_vto_copy_40", "candidate_vto_copy_45"),
   ("candidate_vto_copy_41", "candidate_vto_copy_46"),
   ("candidate_vto_copy_42", "candidate_vto_copy_47"),
   ("candidate_vto_copy_44", "candidate_vto_copy_39"),
   ("candidate_vto_copy_45", "candidate_vto_copy_40"),
   ("candidate_vto_copy_46", "candidate_vto_copy_41"),
   ("candidate_vto_copy_47", "candidate_vto_copy_42")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_dx.WitnessBounds.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_5", "candidate_vcat_3", "candidate_vcat_4", "candidate_vmm_8",
   "candidate_vto_copy_36", "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39",
   "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.OutputCastsSource
