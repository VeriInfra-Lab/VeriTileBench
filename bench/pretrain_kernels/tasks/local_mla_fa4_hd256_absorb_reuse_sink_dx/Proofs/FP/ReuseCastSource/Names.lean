import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseCastSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r109_value", "r122_value"),
   ("r109_z", "r122_z"),
   ("r110_value", "r123_value"),
   ("r110_z", "r123_z"),
   ("r111_value", "r124_value"),
   ("r111_z", "r124_z"),
   ("r122_value", "r109_value"),
   ("r122_z", "r109_z"),
   ("r123_value", "r110_value"),
   ("r123_z", "r110_z"),
   ("r124_value", "r111_value"),
   ("r124_z", "r111_z"),
   ("r86_value", "r96_value"),
   ("r86_z", "r96_z"),
   ("r87_value", "r97_value"),
   ("r87_z", "r97_z"),
   ("r88_value", "r98_value"),
   ("r88_z", "r98_z"),
   ("r96_value", "r86_value"),
   ("r96_z", "r86_z"),
   ("r97_value", "r87_value"),
   ("r97_z", "r87_z"),
   ("r98_value", "r88_value"),
   ("r98_z", "r88_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vcat_5", "candidate_vcat_6"),
   ("candidate_vcat_6", "candidate_vcat_7"),
   ("candidate_vcat_7", "candidate_vcat_5"),
   ("candidate_vto_copy_34", "candidate_vto_copy_52"),
   ("candidate_vto_copy_35", "candidate_vto_copy_53"),
   ("candidate_vto_copy_36", "candidate_vto_copy_54"),
   ("candidate_vto_copy_43", "candidate_vto_copy_34"),
   ("candidate_vto_copy_44", "candidate_vto_copy_35"),
   ("candidate_vto_copy_45", "candidate_vto_copy_36"),
   ("candidate_vto_copy_52", "candidate_vto_copy_43"),
   ("candidate_vto_copy_53", "candidate_vto_copy_44"),
   ("candidate_vto_copy_54", "candidate_vto_copy_45")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vbmm_5", "candidate_vcat_5", "candidate_vcat_6", "candidate_vto_copy_43",
   "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_52", "candidate_vto_copy_53",
   "candidate_vto_copy_54"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseCastSource
