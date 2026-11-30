import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.SignedRotationSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r117_value", "r148_value"),
   ("r117_z", "r148_z"),
   ("r118_value", "r149_value"),
   ("r118_z", "r149_z"),
   ("r119_value", "r150_value"),
   ("r119_z", "r150_z"),
   ("r120_value", "r151_value"),
   ("r120_z", "r151_z"),
   ("r121_value", "r152_value"),
   ("r121_z", "r152_z"),
   ("r122_value", "r153_value"),
   ("r122_z", "r153_z"),
   ("r123_value", "r154_value"),
   ("r123_z", "r154_z"),
   ("r124_value", "r155_value"),
   ("r124_z", "r155_z"),
   ("r125_value", "r156_value"),
   ("r125_z", "r156_z"),
   ("r126_value", "r157_value"),
   ("r126_z", "r157_z"),
   ("r127_value", "r158_value"),
   ("r127_z", "r158_z"),
   ("r128_value", "r159_value"),
   ("r128_z", "r159_z"),
   ("r129_value", "r160_value"),
   ("r129_z", "r160_z"),
   ("r130_value", "r161_value"),
   ("r130_z", "r161_z"),
   ("r131_value", "r162_value"),
   ("r131_z", "r162_z"),
   ("r148_value", "r117_value"),
   ("r148_z", "r117_z"),
   ("r149_value", "r118_value"),
   ("r149_z", "r118_z"),
   ("r150_value", "r119_value"),
   ("r150_z", "r119_z"),
   ("r151_value", "r120_value"),
   ("r151_z", "r120_z"),
   ("r152_value", "r121_value"),
   ("r152_z", "r121_z"),
   ("r153_value", "r122_value"),
   ("r153_z", "r122_z"),
   ("r154_value", "r123_value"),
   ("r154_z", "r123_z"),
   ("r155_value", "r124_value"),
   ("r155_z", "r124_z"),
   ("r156_value", "r125_value"),
   ("r156_z", "r125_z"),
   ("r157_value", "r126_value"),
   ("r157_z", "r126_z"),
   ("r158_value", "r127_value"),
   ("r158_z", "r127_z"),
   ("r159_value", "r128_value"),
   ("r159_z", "r128_z"),
   ("r160_value", "r129_value"),
   ("r160_z", "r129_z"),
   ("r161_value", "r130_value"),
   ("r161_z", "r130_z"),
   ("r162_value", "r131_value"),
   ("r162_z", "r131_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_10", "candidate_vcat_7"),
   ("candidate_vadd_12", "candidate_vadd_15"),
   ("candidate_vadd_13", "candidate_vadd_16"),
   ("candidate_vadd_14", "candidate_vadd_17"),
   ("candidate_vadd_15", "candidate_vadd_18"),
   ("candidate_vadd_16", "candidate_vadd_13"),
   ("candidate_vadd_17", "candidate_vadd_14"),
   ("candidate_vadd_18", "candidate_vadd_12"),
   ("candidate_vcat_11", "candidate_vcat_5"),
   ("candidate_vcat_5", "candidate_vcat_11"),
   ("candidate_vcat_7", "candidate_vadd_10"),
   ("candidate_vmul_27", "candidate_vmul_37"),
   ("candidate_vmul_28", "candidate_vmul_38"),
   ("candidate_vmul_29", "candidate_vmul_39"),
   ("candidate_vmul_30", "candidate_vmul_40"),
   ("candidate_vmul_37", "candidate_vmul_27"),
   ("candidate_vmul_38", "candidate_vmul_28"),
   ("candidate_vmul_39", "candidate_vmul_29"),
   ("candidate_vmul_40", "candidate_vmul_30"),
   ("candidate_vselect_backward", "candidate_vselect_backward_4"),
   ("candidate_vselect_backward_1", "candidate_vselect_backward"),
   ("candidate_vselect_backward_2", "candidate_vselect_backward_1"),
   ("candidate_vselect_backward_3", "candidate_vselect_backward_2"),
   ("candidate_vselect_backward_4", "candidate_vselect_backward_3"),
   ("candidate_vsum_1", "candidate_vsum_3"),
   ("candidate_vsum_3", "candidate_vsum_1")]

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
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_12", "candidate_vadd_13", "candidate_vadd_14",
   "candidate_vadd_15", "candidate_vcat_5", "candidate_vmul_27", "candidate_vmul_28",
   "candidate_vmul_29", "candidate_vmul_30", "candidate_vneg_2", "candidate_vneg_3",
   "candidate_vselect_backward_1", "candidate_vselect_backward_2", "candidate_vselect_backward_3", "candidate_vselect_backward_4",
   "candidate_vsum_1", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26",
   "candidate_vto_copy_27"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.SignedRotationSource
