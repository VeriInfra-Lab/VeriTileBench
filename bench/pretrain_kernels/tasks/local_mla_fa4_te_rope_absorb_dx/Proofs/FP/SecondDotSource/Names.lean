import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.SecondDotSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r66_col", "r77_col"),
   ("r66_group", "r77_group"),
   ("r66_lane", "r77_lane"),
   ("r66_left", "r77_left"),
   ("r66_right", "r77_right"),
   ("r66_row", "r77_row"),
   ("r66_value", "r77_value"),
   ("r67_value", "r78_value"),
   ("r67_z", "r78_z"),
   ("r68_value", "r79_value"),
   ("r68_z", "r79_z"),
   ("r69_value", "r80_value"),
   ("r69_z", "r80_z"),
   ("r70_value", "r81_value"),
   ("r70_z", "r81_z"),
   ("r71_value", "r82_value"),
   ("r71_z", "r82_z"),
   ("r77_col", "r66_col"),
   ("r77_group", "r66_group"),
   ("r77_lane", "r66_lane"),
   ("r77_left", "r66_left"),
   ("r77_right", "r66_right"),
   ("r77_row", "r66_row"),
   ("r77_value", "r66_value"),
   ("r78_value", "r67_value"),
   ("r78_z", "r67_z"),
   ("r79_value", "r68_value"),
   ("r79_z", "r68_z"),
   ("r80_value", "r69_value"),
   ("r80_z", "r69_z"),
   ("r81_value", "r70_value"),
   ("r81_z", "r70_z"),
   ("r82_value", "r71_value"),
   ("r82_z", "r71_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_11", "candidate_vadd_7"),
   ("candidate_vadd_7", "candidate_vadd_11"),
   ("candidate_vbmm_10", "candidate_vbmm_4"),
   ("candidate_vbmm_4", "candidate_vbmm_10"),
   ("candidate_vgt_1", "candidate_vgt_3"),
   ("candidate_vgt_3", "candidate_vgt_1"),
   ("candidate_vmasked_fill_3", "candidate_vmasked_fill_5"),
   ("candidate_vmasked_fill_5", "candidate_vmasked_fill_3"),
   ("candidate_vmul_20", "candidate_vmul_26"),
   ("candidate_vmul_26", "candidate_vmul_20"),
   ("candidate_vto_copy_23", "candidate_vto_copy_41"),
   ("candidate_vto_copy_24", "candidate_vto_copy_42"),
   ("candidate_vto_copy_41", "candidate_vto_copy_23"),
   ("candidate_vto_copy_42", "candidate_vto_copy_24")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_7", "candidate_vbmm_4", "candidate_vgt_1", "candidate_vmasked_fill_3",
   "candidate_vmul_20", "candidate_vsub_3", "candidate_vto_copy_23", "candidate_vto_copy_24"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.SecondDotSource
