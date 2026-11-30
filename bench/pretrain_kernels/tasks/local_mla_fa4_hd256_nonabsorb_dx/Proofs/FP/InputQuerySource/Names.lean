import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.InputQuerySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r145_col", "r176_col"),
   ("r145_lane", "r176_lane"),
   ("r145_left", "r176_left"),
   ("r145_right", "r176_right"),
   ("r145_row", "r176_row"),
   ("r145_value", "r176_value"),
   ("r146_value", "r177_value"),
   ("r146_z", "r177_z"),
   ("r147_value", "r178_value"),
   ("r147_z", "r178_z"),
   ("r148_value", "r179_value"),
   ("r148_z", "r179_z"),
   ("r149_value", "r180_value"),
   ("r149_z", "r180_z"),
   ("r150_lane", "r181_lane"),
   ("r150_value", "r181_value"),
   ("r150_z", "r181_z"),
   ("r151_value", "r182_value"),
   ("r151_z", "r182_z"),
   ("r152_value", "r183_value"),
   ("r152_z", "r183_z"),
   ("r153_value", "r184_value"),
   ("r153_z", "r184_z"),
   ("r154_value", "r185_value"),
   ("r154_z", "r185_z"),
   ("r155_value", "r186_value"),
   ("r155_z", "r186_z"),
   ("r156_value", "r187_value"),
   ("r156_z", "r187_z"),
   ("r157_value", "r188_value"),
   ("r157_z", "r188_z"),
   ("r158_value", "r189_value"),
   ("r158_z", "r189_z"),
   ("r159_value", "r190_value"),
   ("r159_z", "r190_z"),
   ("r160_col", "r191_col"),
   ("r160_lane", "r191_lane"),
   ("r160_left", "r191_left"),
   ("r160_right", "r191_right"),
   ("r160_row", "r191_row"),
   ("r160_value", "r191_value"),
   ("r161_value", "r192_value"),
   ("r161_z", "r192_z"),
   ("r176_col", "r145_col"),
   ("r176_lane", "r145_lane"),
   ("r176_left", "r145_left"),
   ("r176_right", "r145_right"),
   ("r176_row", "r145_row"),
   ("r176_value", "r145_value"),
   ("r177_value", "r146_value"),
   ("r177_z", "r146_z"),
   ("r178_value", "r147_value"),
   ("r178_z", "r147_z"),
   ("r179_value", "r148_value"),
   ("r179_z", "r148_z"),
   ("r180_value", "r149_value"),
   ("r180_z", "r149_z"),
   ("r181_lane", "r150_lane"),
   ("r181_value", "r150_value"),
   ("r181_z", "r150_z"),
   ("r182_value", "r151_value"),
   ("r182_z", "r151_z"),
   ("r183_value", "r152_value"),
   ("r183_z", "r152_z"),
   ("r184_value", "r153_value"),
   ("r184_z", "r153_z"),
   ("r185_value", "r154_value"),
   ("r185_z", "r154_z"),
   ("r186_value", "r155_value"),
   ("r186_z", "r155_z"),
   ("r187_value", "r156_value"),
   ("r187_z", "r156_z"),
   ("r188_value", "r157_value"),
   ("r188_z", "r157_z"),
   ("r189_value", "r158_value"),
   ("r189_z", "r158_z"),
   ("r190_value", "r159_value"),
   ("r190_z", "r159_z"),
   ("r191_col", "r160_col"),
   ("r191_lane", "r160_lane"),
   ("r191_left", "r160_left"),
   ("r191_right", "r160_right"),
   ("r191_row", "r160_row"),
   ("r191_value", "r160_value"),
   ("r192_value", "r161_value"),
   ("r192_z", "r161_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_19", "candidate_vadd_22"),
   ("candidate_vadd_20", "candidate_vadd_23"),
   ("candidate_vadd_22", "candidate_vadd_19"),
   ("candidate_vadd_23", "candidate_vadd_20"),
   ("candidate_vcat_11", "candidate_vcat_5"),
   ("candidate_vcat_5", "candidate_vcat_11"),
   ("candidate_vmm_10", "candidate_vmm_6"),
   ("candidate_vmm_11", "candidate_vmm_7"),
   ("candidate_vmm_5", "candidate_vmm_9"),
   ("candidate_vmm_6", "candidate_vmm_10"),
   ("candidate_vmm_7", "candidate_vmm_11"),
   ("candidate_vmm_9", "candidate_vmm_5"),
   ("candidate_vmul_38", "candidate_vmul_48"),
   ("candidate_vmul_39", "candidate_vmul_49"),
   ("candidate_vmul_40", "candidate_vmul_50"),
   ("candidate_vmul_41", "candidate_vmul_51"),
   ("candidate_vmul_42", "candidate_vmul_52"),
   ("candidate_vmul_43", "candidate_vmul_53"),
   ("candidate_vmul_44", "candidate_vmul_54"),
   ("candidate_vmul_48", "candidate_vmul_38"),
   ("candidate_vmul_49", "candidate_vmul_39"),
   ("candidate_vmul_50", "candidate_vmul_40"),
   ("candidate_vmul_51", "candidate_vmul_41"),
   ("candidate_vmul_52", "candidate_vmul_42"),
   ("candidate_vmul_53", "candidate_vmul_43"),
   ("candidate_vmul_54", "candidate_vmul_44"),
   ("candidate_vsum_3", "candidate_vsum_5"),
   ("candidate_vsum_5", "candidate_vsum_3"),
   ("candidate_vto_copy_34", "candidate_vto_copy_54"),
   ("candidate_vto_copy_35", "candidate_vto_copy_55"),
   ("candidate_vto_copy_54", "candidate_vto_copy_34"),
   ("candidate_vto_copy_55", "candidate_vto_copy_35")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_22", "candidate_vadd_23", "candidate_vcat_11", "candidate_vdiv_1",
   "candidate_vmm_10", "candidate_vmm_11", "candidate_vmm_9", "candidate_vmul_48",
   "candidate_vmul_49", "candidate_vmul_50", "candidate_vmul_51", "candidate_vmul_52",
   "candidate_vmul_53", "candidate_vmul_54", "candidate_vpow_5", "candidate_vpow_6",
   "candidate_vrsqrt", "candidate_vsum_5", "candidate_vto_copy", "candidate_vto_copy_1",
   "candidate_vto_copy_16", "candidate_vto_copy_2", "candidate_vto_copy_54", "candidate_vto_copy_55",
   "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.InputQuerySource
