import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r143_value", "r164_value"),
   ("r143_z", "r164_z"),
   ("r144_col", "r147_col"),
   ("r144_lane", "r147_lane"),
   ("r144_left", "r147_left"),
   ("r144_right", "r147_right"),
   ("r144_row", "r147_row"),
   ("r144_value", "r162_value"),
   ("r145_col", "r148_col"),
   ("r145_lane", "r148_lane"),
   ("r145_left", "r148_left"),
   ("r145_right", "r148_right"),
   ("r145_row", "r148_row"),
   ("r145_value", "r163_value"),
   ("r146_value", "r143_value"),
   ("r146_z", "r143_z"),
   ("r147_col", "r144_col"),
   ("r147_lane", "r144_lane"),
   ("r147_left", "r144_left"),
   ("r147_right", "r144_right"),
   ("r147_row", "r144_row"),
   ("r147_value", "r144_value"),
   ("r147_z", "r162_z"),
   ("r148_col", "r145_col"),
   ("r148_lane", "r145_lane"),
   ("r148_left", "r145_left"),
   ("r148_right", "r145_right"),
   ("r148_row", "r145_row"),
   ("r148_value", "r145_value"),
   ("r148_z", "r160_z"),
   ("r149_value", "r146_value"),
   ("r149_z", "r146_z"),
   ("r150_lane", "r153_lane"),
   ("r150_value", "r147_value"),
   ("r150_z", "r147_z"),
   ("r151_value", "r148_value"),
   ("r151_z", "r148_z"),
   ("r152_value", "r149_value"),
   ("r152_z", "r149_z"),
   ("r153_lane", "r150_lane"),
   ("r153_value", "r150_value"),
   ("r153_z", "r150_z"),
   ("r154_value", "r151_value"),
   ("r154_z", "r151_z"),
   ("r155_value", "r152_value"),
   ("r155_z", "r152_z"),
   ("r156_value", "r153_value"),
   ("r156_z", "r153_z"),
   ("r157_value", "r154_value"),
   ("r157_z", "r154_z"),
   ("r158_value", "r155_value"),
   ("r158_z", "r155_z"),
   ("r159_value", "r156_value"),
   ("r159_z", "r156_z"),
   ("r160_col", "r163_col"),
   ("r160_lane", "r163_lane"),
   ("r160_left", "r163_left"),
   ("r160_right", "r163_right"),
   ("r160_row", "r163_row"),
   ("r160_value", "r157_value"),
   ("r160_z", "r157_z"),
   ("r161_value", "r158_value"),
   ("r161_z", "r158_z"),
   ("r162_value", "r159_value"),
   ("r162_z", "r159_z"),
   ("r163_col", "r160_col"),
   ("r163_lane", "r160_lane"),
   ("r163_left", "r160_left"),
   ("r163_right", "r160_right"),
   ("r163_row", "r160_row"),
   ("r163_value", "r160_value"),
   ("r164_value", "r161_value"),
   ("r164_z", "r161_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_17", "candidate_vadd_19"),
   ("candidate_vadd_18", "candidate_vadd_20"),
   ("candidate_vadd_19", "candidate_vadd_17"),
   ("candidate_vadd_20", "candidate_vadd_18"),
   ("candidate_vdiv_1", "candidate_vdiv_4"),
   ("candidate_vdiv_4", "candidate_vdiv_1"),
   ("candidate_vpow_5", "candidate_vpow_8"),
   ("candidate_vpow_6", "candidate_vpow_9"),
   ("candidate_vpow_8", "candidate_vpow_5"),
   ("candidate_vpow_9", "candidate_vpow_6"),
   ("candidate_vto_copy_16", "candidate_vto_copy_20"),
   ("candidate_vto_copy_20", "candidate_vto_copy_16"),
   ("candidate_vto_copy_34", "candidate_vto_copy_42"),
   ("candidate_vto_copy_35", "candidate_vto_copy_43"),
   ("candidate_vto_copy_42", "candidate_vto_copy_34"),
   ("candidate_vto_copy_43", "candidate_vto_copy_35")]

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
  ["candidate_vadd_17", "candidate_vadd_18", "candidate_vcat_5", "candidate_vcat_6",
   "candidate_vdiv_4", "candidate_vmm_5", "candidate_vmm_6", "candidate_vmm_7",
   "candidate_vmul_38", "candidate_vmul_39", "candidate_vmul_40", "candidate_vmul_41",
   "candidate_vmul_42", "candidate_vmul_43", "candidate_vmul_44", "candidate_vpow_8",
   "candidate_vpow_9", "candidate_vrsqrt", "candidate_vsum_3", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_3",
   "candidate_vto_copy_42", "candidate_vto_copy_43", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.CandidateTailSource
