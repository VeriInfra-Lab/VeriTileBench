import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateFirstBackwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r100_value", "r103_value"),
   ("r100_z", "r103_z"),
   ("r101_col", "r98_col"),
   ("r101_group", "r98_group"),
   ("r101_lane", "r98_lane"),
   ("r101_left", "r98_left"),
   ("r101_right", "r98_right"),
   ("r101_row", "r98_row"),
   ("r101_value", "r98_value"),
   ("r102_value", "r99_value"),
   ("r102_z", "r99_z"),
   ("r103_value", "r100_value"),
   ("r103_z", "r100_z"),
   ("r104_col", "r101_col"),
   ("r104_group", "r101_group"),
   ("r104_lane", "r101_lane"),
   ("r104_left", "r101_left"),
   ("r104_right", "r101_right"),
   ("r104_row", "r101_row"),
   ("r104_value", "r101_value"),
   ("r105_value", "r102_value"),
   ("r105_z", "r102_z"),
   ("r98_col", "r104_col"),
   ("r98_group", "r104_group"),
   ("r98_lane", "r104_lane"),
   ("r98_left", "r104_left"),
   ("r98_right", "r104_right"),
   ("r98_row", "r104_row"),
   ("r98_value", "r104_value"),
   ("r99_value", "r105_value"),
   ("r99_z", "r105_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vto_copy_36", "candidate_vto_copy_37"),
   ("candidate_vto_copy_37", "candidate_vto_copy_38"),
   ("candidate_vto_copy_38", "candidate_vto_copy_39"),
   ("candidate_vto_copy_39", "candidate_vto_copy_40"),
   ("candidate_vto_copy_40", "candidate_vto_copy_41"),
   ("candidate_vto_copy_41", "candidate_vto_copy_36"),
   ("candidate_vto_copy_42", "candidate_vto_copy_43"),
   ("candidate_vto_copy_43", "candidate_vto_copy_44"),
   ("candidate_vto_copy_44", "candidate_vto_copy_42")]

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
  ["candidate_vadd_12", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_13",
   "candidate_vbmm_14", "candidate_vbmm_5", "candidate_vcat_3", "candidate_vcat_4",
   "candidate_vcat_5", "candidate_vcat_6", "candidate_vexp", "candidate_vgt_4",
   "candidate_vmasked_fill_6", "candidate_vmm_8", "candidate_vmul_23", "candidate_vmul_24",
   "candidate_vmul_25", "candidate_vmul_27", "candidate_vsub_6", "candidate_vsub_7",
   "candidate_vsub_8", "candidate_vsum_1", "candidate_vto_copy_36", "candidate_vto_copy_37",
   "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40", "candidate_vto_copy_42",
   "candidate_vto_copy_43"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateFirstBackwardSource
