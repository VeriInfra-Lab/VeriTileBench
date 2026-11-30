import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.CandidatePair

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) := []

private def regionStrings : List (String × String) := []

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_dx.WitnessInput.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_10", "candidate_vadd_11",
   "candidate_vadd_12", "candidate_vadd_13", "candidate_vadd_14", "candidate_vadd_15",
   "candidate_vadd_16", "candidate_vadd_17", "candidate_vadd_18", "candidate_vadd_19",
   "candidate_vadd_2", "candidate_vadd_20", "candidate_vadd_21", "candidate_vadd_22",
   "candidate_vadd_23", "candidate_vadd_3", "candidate_vadd_4", "candidate_vadd_5",
   "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13",
   "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_17",
   "candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_20", "candidate_vbmm_21",
   "candidate_vbmm_4", "candidate_vbmm_5", "candidate_vbmm_6", "candidate_vbmm_7",
   "candidate_vbmm_8", "candidate_vbmm_9", "candidate_vcat", "candidate_vcat_1",
   "candidate_vcat_11", "candidate_vcat_12", "candidate_vcat_3", "candidate_vcat_4",
   "candidate_vcat_5", "candidate_vcat_6", "candidate_vcat_7", "candidate_vcat_8",
   "candidate_vcat_9", "candidate_vdiv", "candidate_vdiv_1", "candidate_vexp",
   "candidate_vexp_1", "candidate_vgt_2", "candidate_vgt_3", "candidate_vgt_4",
   "candidate_vgt_5", "candidate_vlogsumexp_2", "candidate_vlogsumexp_3", "candidate_vmasked_fill_4",
   "candidate_vmasked_fill_5", "candidate_vmasked_fill_6", "candidate_vmasked_fill_7", "candidate_vmean",
   "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1", "candidate_vmm_10",
   "candidate_vmm_11", "candidate_vmm_2", "candidate_vmm_8", "candidate_vmm_9",
   "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_11",
   "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15",
   "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_2",
   "candidate_vmul_21", "candidate_vmul_22", "candidate_vmul_23", "candidate_vmul_24",
   "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_27", "candidate_vmul_28",
   "candidate_vmul_29", "candidate_vmul_3", "candidate_vmul_30", "candidate_vmul_31",
   "candidate_vmul_32", "candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_35",
   "candidate_vmul_36", "candidate_vmul_37", "candidate_vmul_38", "candidate_vmul_39",
   "candidate_vmul_4", "candidate_vmul_40", "candidate_vmul_41", "candidate_vmul_42",
   "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45", "candidate_vmul_46",
   "candidate_vmul_47", "candidate_vmul_48", "candidate_vmul_49", "candidate_vmul_5",
   "candidate_vmul_50", "candidate_vmul_51", "candidate_vmul_52", "candidate_vmul_53",
   "candidate_vmul_54", "candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8",
   "candidate_vmul_9", "candidate_vneg", "candidate_vneg_1", "candidate_vpow_1",
   "candidate_vpow_2", "candidate_vpow_3", "candidate_vpow_4", "candidate_vpow_5",
   "candidate_vpow_6", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vslice_backward",
   "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vsoftmax_2",
   "candidate_vsoftmax_3", "candidate_vsub", "candidate_vsub_1", "candidate_vsub_10",
   "candidate_vsub_11", "candidate_vsub_4", "candidate_vsub_5", "candidate_vsub_6",
   "candidate_vsub_7", "candidate_vsub_8", "candidate_vsub_9", "candidate_vsum_1",
   "candidate_vsum_2", "candidate_vsum_3", "candidate_vsum_4", "candidate_vsum_5",
   "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_16", "candidate_vto_copy_17",
   "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_3",
   "candidate_vto_copy_30", "candidate_vto_copy_31", "candidate_vto_copy_32", "candidate_vto_copy_33",
   "candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vto_copy_36", "candidate_vto_copy_37",
   "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_4", "candidate_vto_copy_40",
   "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43", "candidate_vto_copy_44",
   "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48",
   "candidate_vto_copy_49", "candidate_vto_copy_5", "candidate_vto_copy_50", "candidate_vto_copy_51",
   "candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55",
   "candidate_vto_copy_6", "input0", "input1", "out",
   "parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.CandidatePair
