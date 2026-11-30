import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateLateSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r135_lane", "r161_lane"),
   ("r135_value", "r161_value"),
   ("r135_z", "r161_z"),
   ("r136_col", "r162_col"),
   ("r136_group", "r162_group"),
   ("r136_lane", "r162_lane"),
   ("r136_left", "r162_left"),
   ("r136_right", "r162_right"),
   ("r136_row", "r162_row"),
   ("r136_value", "r162_value"),
   ("r137_col", "r163_col"),
   ("r137_group", "r163_group"),
   ("r137_lane", "r163_lane"),
   ("r137_left", "r163_left"),
   ("r137_right", "r163_right"),
   ("r137_row", "r163_row"),
   ("r137_value", "r163_value"),
   ("r138_value", "r164_value"),
   ("r138_z", "r164_z"),
   ("r139_value", "r165_value"),
   ("r139_z", "r165_z"),
   ("r140_value", "r166_value"),
   ("r140_z", "r166_z"),
   ("r141_value", "r167_value"),
   ("r141_z", "r167_z"),
   ("r142_value", "r168_value"),
   ("r142_z", "r168_z"),
   ("r143_value", "r169_value"),
   ("r143_z", "r169_z"),
   ("r144_value", "r170_value"),
   ("r144_z", "r170_z"),
   ("r145_value", "r171_value"),
   ("r145_z", "r171_z"),
   ("r146_value", "r172_value"),
   ("r146_z", "r172_z"),
   ("r147_value", "r173_value"),
   ("r147_z", "r173_z"),
   ("r148_value", "r174_value"),
   ("r148_z", "r174_z"),
   ("r149_value", "r175_value"),
   ("r149_z", "r175_z"),
   ("r150_value", "r176_value"),
   ("r150_z", "r176_z"),
   ("r151_value", "r177_value"),
   ("r151_z", "r177_z"),
   ("r152_value", "r178_value"),
   ("r152_z", "r178_z"),
   ("r153_value", "r179_value"),
   ("r153_z", "r179_z"),
   ("r154_value", "r180_value"),
   ("r154_z", "r180_z"),
   ("r155_value", "r181_value"),
   ("r155_z", "r181_z"),
   ("r156_value", "r182_value"),
   ("r156_z", "r182_z"),
   ("r157_value", "r183_value"),
   ("r157_z", "r183_z"),
   ("r158_value", "r184_value"),
   ("r158_z", "r184_z"),
   ("r159_value", "r185_value"),
   ("r159_z", "r185_z"),
   ("r160_value", "r186_value"),
   ("r160_z", "r186_z"),
   ("r161_lane", "r135_lane"),
   ("r161_value", "r187_value"),
   ("r161_z", "r187_z"),
   ("r162_col", "r136_col"),
   ("r162_group", "r136_group"),
   ("r162_lane", "r136_lane"),
   ("r162_left", "r136_left"),
   ("r162_right", "r136_right"),
   ("r162_row", "r136_row"),
   ("r162_value", "r188_value"),
   ("r162_z", "r188_z"),
   ("r163_col", "r137_col"),
   ("r163_group", "r137_group"),
   ("r163_lane", "r137_lane"),
   ("r163_left", "r137_left"),
   ("r163_right", "r137_right"),
   ("r163_row", "r137_row"),
   ("r163_value", "r189_value"),
   ("r163_z", "r189_z"),
   ("r164_lane", "r190_lane"),
   ("r164_value", "r190_value"),
   ("r164_z", "r190_z"),
   ("r165_value", "r191_value"),
   ("r165_z", "r191_z"),
   ("r166_value", "r192_value"),
   ("r166_z", "r192_z"),
   ("r167_value", "r193_value"),
   ("r167_z", "r193_z"),
   ("r168_value", "r194_value"),
   ("r168_z", "r194_z"),
   ("r169_value", "r195_value"),
   ("r169_z", "r195_z"),
   ("r170_value", "r196_value"),
   ("r170_z", "r196_z"),
   ("r171_value", "r197_value"),
   ("r171_z", "r197_z"),
   ("r172_value", "r198_value"),
   ("r172_z", "r198_z"),
   ("r173_value", "r199_value"),
   ("r173_z", "r199_z"),
   ("r174_value", "r200_value"),
   ("r174_z", "r200_z"),
   ("r175_col", "r201_col"),
   ("r175_lane", "r201_lane"),
   ("r175_left", "r201_left"),
   ("r175_right", "r201_right"),
   ("r175_row", "r201_row"),
   ("r175_value", "r201_value"),
   ("r175_z", "r149_z"),
   ("r176_col", "r202_col"),
   ("r176_lane", "r202_lane"),
   ("r176_left", "r202_left"),
   ("r176_right", "r202_right"),
   ("r176_row", "r202_row"),
   ("r176_value", "r202_value"),
   ("r176_z", "r150_z"),
   ("r177_value", "r203_value"),
   ("r177_z", "r203_z"),
   ("r178_value", "r204_value"),
   ("r178_z", "r204_z"),
   ("r179_value", "r205_value"),
   ("r179_z", "r205_z"),
   ("r180_value", "r206_value"),
   ("r180_z", "r206_z"),
   ("r181_lane", "r207_lane"),
   ("r181_value", "r207_value"),
   ("r181_z", "r207_z"),
   ("r182_value", "r208_value"),
   ("r182_z", "r208_z"),
   ("r183_value", "r209_value"),
   ("r183_z", "r209_z"),
   ("r184_value", "r210_value"),
   ("r184_z", "r210_z"),
   ("r185_value", "r211_value"),
   ("r185_z", "r211_z"),
   ("r186_value", "r212_value"),
   ("r186_z", "r212_z"),
   ("r187_value", "r213_value"),
   ("r187_z", "r213_z"),
   ("r188_value", "r214_value"),
   ("r188_z", "r214_z"),
   ("r189_value", "r215_value"),
   ("r189_z", "r215_z"),
   ("r190_lane", "r164_lane"),
   ("r190_value", "r216_value"),
   ("r190_z", "r216_z"),
   ("r191_col", "r217_col"),
   ("r191_lane", "r217_lane"),
   ("r191_left", "r217_left"),
   ("r191_right", "r217_right"),
   ("r191_row", "r217_row"),
   ("r191_value", "r217_value"),
   ("r191_z", "r139_z"),
   ("r192_value", "r218_value"),
   ("r192_z", "r218_z"),
   ("r193_value", "r141_value"),
   ("r193_z", "r141_z"),
   ("r194_value", "r142_value"),
   ("r194_z", "r142_z"),
   ("r195_value", "r143_value"),
   ("r195_z", "r143_z"),
   ("r196_value", "r144_value"),
   ("r196_z", "r144_z"),
   ("r197_value", "r145_value"),
   ("r197_z", "r145_z"),
   ("r198_value", "r146_value"),
   ("r198_z", "r146_z"),
   ("r199_value", "r147_value"),
   ("r199_z", "r147_z"),
   ("r200_value", "r148_value"),
   ("r200_z", "r148_z"),
   ("r201_col", "r175_col"),
   ("r201_lane", "r175_lane"),
   ("r201_left", "r175_left"),
   ("r201_right", "r175_right"),
   ("r201_row", "r175_row"),
   ("r201_value", "r149_value"),
   ("r202_col", "r176_col"),
   ("r202_lane", "r176_lane"),
   ("r202_left", "r176_left"),
   ("r202_right", "r176_right"),
   ("r202_row", "r176_row"),
   ("r202_value", "r150_value"),
   ("r203_value", "r151_value"),
   ("r203_z", "r151_z"),
   ("r204_value", "r152_value"),
   ("r204_z", "r152_z"),
   ("r205_value", "r153_value"),
   ("r205_z", "r153_z"),
   ("r206_value", "r154_value"),
   ("r206_z", "r154_z"),
   ("r207_lane", "r181_lane"),
   ("r207_value", "r155_value"),
   ("r207_z", "r155_z"),
   ("r208_value", "r156_value"),
   ("r208_z", "r156_z"),
   ("r209_value", "r157_value"),
   ("r209_z", "r157_z"),
   ("r210_value", "r158_value"),
   ("r210_z", "r158_z"),
   ("r211_value", "r159_value"),
   ("r211_z", "r159_z"),
   ("r212_value", "r160_value"),
   ("r212_z", "r160_z"),
   ("r213_value", "r135_value"),
   ("r213_z", "r135_z"),
   ("r214_value", "r136_value"),
   ("r214_z", "r162_z"),
   ("r215_value", "r137_value"),
   ("r215_z", "r163_z"),
   ("r216_value", "r138_value"),
   ("r216_z", "r138_z"),
   ("r217_col", "r191_col"),
   ("r217_lane", "r191_lane"),
   ("r217_left", "r191_left"),
   ("r217_right", "r191_right"),
   ("r217_row", "r191_row"),
   ("r217_value", "r139_value"),
   ("r218_value", "r140_value"),
   ("r218_z", "r140_z")]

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
abbrev former := local_mla_fa4_absorb_dx.WitnessBounds.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vadd_15", "candidate_vadd_16", "candidate_vadd_17",
   "candidate_vadd_18", "candidate_vadd_19", "candidate_vadd_20", "candidate_vadd_21",
   "candidate_vadd_22", "candidate_vadd_23", "candidate_vbmm_20", "candidate_vbmm_21",
   "candidate_vcat_11", "candidate_vcat_12", "candidate_vcat_7", "candidate_vcat_8",
   "candidate_vcat_9", "candidate_vdiv", "candidate_vdiv_1", "candidate_vmm_10",
   "candidate_vmm_11", "candidate_vmm_9", "candidate_vmul_33", "candidate_vmul_34",
   "candidate_vmul_35", "candidate_vmul_36", "candidate_vmul_37", "candidate_vmul_38",
   "candidate_vmul_39", "candidate_vmul_40", "candidate_vmul_41", "candidate_vmul_42",
   "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45", "candidate_vmul_46",
   "candidate_vmul_47", "candidate_vmul_48", "candidate_vmul_49", "candidate_vmul_50",
   "candidate_vmul_51", "candidate_vmul_52", "candidate_vmul_53", "candidate_vmul_54",
   "candidate_vneg", "candidate_vneg_1", "candidate_vpow_3", "candidate_vpow_4",
   "candidate_vpow_5", "candidate_vpow_6", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3",
   "candidate_vsum_3", "candidate_vsum_4", "candidate_vsum_5", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_16", "candidate_vto_copy_18", "candidate_vto_copy_2",
   "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_52",
   "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateLateSource
