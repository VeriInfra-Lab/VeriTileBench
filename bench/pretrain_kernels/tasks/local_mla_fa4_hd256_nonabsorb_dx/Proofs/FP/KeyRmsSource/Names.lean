import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.KeyRmsSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r129_value", "r177_value"),
   ("r129_z", "r177_z"),
   ("r130_value", "r178_value"),
   ("r130_z", "r178_z"),
   ("r131_value", "r179_value"),
   ("r131_z", "r179_z"),
   ("r132_value", "r180_value"),
   ("r132_z", "r180_z"),
   ("r133_lane", "r181_lane"),
   ("r133_value", "r181_value"),
   ("r133_z", "r181_z"),
   ("r134_value", "r182_value"),
   ("r134_z", "r182_z"),
   ("r135_value", "r183_value"),
   ("r135_z", "r183_z"),
   ("r136_value", "r184_value"),
   ("r136_z", "r184_z"),
   ("r137_value", "r185_value"),
   ("r137_z", "r185_z"),
   ("r138_value", "r186_value"),
   ("r138_z", "r186_z"),
   ("r139_value", "r187_value"),
   ("r139_z", "r187_z"),
   ("r140_value", "r188_value"),
   ("r140_z", "r188_z"),
   ("r141_value", "r189_value"),
   ("r141_z", "r189_z"),
   ("r142_value", "r190_value"),
   ("r142_z", "r190_z"),
   ("r177_value", "r129_value"),
   ("r177_z", "r129_z"),
   ("r178_value", "r130_value"),
   ("r178_z", "r130_z"),
   ("r179_value", "r131_value"),
   ("r179_z", "r131_z"),
   ("r180_value", "r132_value"),
   ("r180_z", "r132_z"),
   ("r181_lane", "r133_lane"),
   ("r181_value", "r133_value"),
   ("r181_z", "r133_z"),
   ("r182_value", "r134_value"),
   ("r182_z", "r134_z"),
   ("r183_value", "r135_value"),
   ("r183_z", "r135_z"),
   ("r184_value", "r136_value"),
   ("r184_z", "r136_z"),
   ("r185_value", "r137_value"),
   ("r185_z", "r137_z"),
   ("r186_value", "r138_value"),
   ("r186_z", "r138_z"),
   ("r187_value", "r139_value"),
   ("r187_z", "r139_z"),
   ("r188_value", "r140_value"),
   ("r188_z", "r140_z"),
   ("r189_value", "r141_value"),
   ("r189_z", "r141_z"),
   ("r190_value", "r142_value"),
   ("r190_z", "r142_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_18", "candidate_vadd_22"),
   ("candidate_vadd_22", "candidate_vadd_18"),
   ("candidate_vdiv", "candidate_vdiv_1"),
   ("candidate_vdiv_1", "candidate_vdiv"),
   ("candidate_vmm_10", "candidate_vselect_backward"),
   ("candidate_vmul_31", "candidate_vmul_48"),
   ("candidate_vmul_32", "candidate_vmul_49"),
   ("candidate_vmul_33", "candidate_vmul_50"),
   ("candidate_vmul_34", "candidate_vmul_51"),
   ("candidate_vmul_35", "candidate_vmul_52"),
   ("candidate_vmul_36", "candidate_vmul_53"),
   ("candidate_vmul_37", "candidate_vmul_54"),
   ("candidate_vmul_48", "candidate_vmul_31"),
   ("candidate_vmul_49", "candidate_vmul_32"),
   ("candidate_vmul_50", "candidate_vmul_33"),
   ("candidate_vmul_51", "candidate_vmul_34"),
   ("candidate_vmul_52", "candidate_vmul_35"),
   ("candidate_vmul_53", "candidate_vmul_36"),
   ("candidate_vmul_54", "candidate_vmul_37"),
   ("candidate_vpow_3", "candidate_vpow_5"),
   ("candidate_vpow_4", "candidate_vpow_6"),
   ("candidate_vpow_5", "candidate_vpow_3"),
   ("candidate_vpow_6", "candidate_vpow_4"),
   ("candidate_vrsqrt", "candidate_vrsqrt_1"),
   ("candidate_vrsqrt_1", "candidate_vrsqrt"),
   ("candidate_vselect_backward", "candidate_vmm_10"),
   ("candidate_vsum_2", "candidate_vsum_5"),
   ("candidate_vsum_5", "candidate_vsum_2"),
   ("candidate_vto_copy_1", "candidate_vto_copy_4"),
   ("candidate_vto_copy_16", "candidate_vto_copy_18"),
   ("candidate_vto_copy_18", "candidate_vto_copy_16"),
   ("candidate_vto_copy_32", "candidate_vto_copy_54"),
   ("candidate_vto_copy_33", "candidate_vto_copy_55"),
   ("candidate_vto_copy_4", "candidate_vto_copy_1"),
   ("candidate_vto_copy_54", "candidate_vto_copy_32"),
   ("candidate_vto_copy_55", "candidate_vto_copy_33")]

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
  ["candidate_vadd_22", "candidate_vdiv_1", "candidate_vmm_10", "candidate_vmul_48",
   "candidate_vmul_49", "candidate_vmul_50", "candidate_vmul_51", "candidate_vmul_52",
   "candidate_vmul_53", "candidate_vmul_54", "candidate_vpow_5", "candidate_vpow_6",
   "candidate_vrsqrt", "candidate_vsum_5", "candidate_vto_copy_1", "candidate_vto_copy_16",
   "candidate_vto_copy_54", "candidate_vto_copy_55"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.KeyRmsSource
