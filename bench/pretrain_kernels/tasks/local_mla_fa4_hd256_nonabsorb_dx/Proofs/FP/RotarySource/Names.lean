import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.RotarySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r103_lane", "r135_lane"),
   ("r103_value", "r135_value"),
   ("r103_z", "r135_z"),
   ("r108_value", "r139_value"),
   ("r108_z", "r139_z"),
   ("r109_value", "r140_value"),
   ("r109_z", "r140_z"),
   ("r110_value", "r141_value"),
   ("r110_z", "r141_z"),
   ("r111_value", "r142_value"),
   ("r111_z", "r142_z"),
   ("r112_value", "r143_value"),
   ("r112_z", "r143_z"),
   ("r113_value", "r144_value"),
   ("r113_z", "r144_z"),
   ("r114_value", "r145_value"),
   ("r114_z", "r145_z"),
   ("r115_value", "r146_value"),
   ("r115_z", "r146_z"),
   ("r116_value", "r147_value"),
   ("r116_z", "r147_z"),
   ("r117_value", "r148_value"),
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
   ("r135_lane", "r103_lane"),
   ("r135_value", "r103_value"),
   ("r135_z", "r103_z"),
   ("r139_value", "r108_value"),
   ("r139_z", "r108_z"),
   ("r140_value", "r109_value"),
   ("r140_z", "r109_z"),
   ("r141_value", "r110_value"),
   ("r141_z", "r110_z"),
   ("r142_value", "r111_value"),
   ("r142_z", "r111_z"),
   ("r143_value", "r112_value"),
   ("r143_z", "r112_z"),
   ("r144_value", "r113_value"),
   ("r144_z", "r113_z"),
   ("r145_value", "r114_value"),
   ("r145_z", "r114_z"),
   ("r146_value", "r115_value"),
   ("r146_z", "r115_z"),
   ("r147_value", "r116_value"),
   ("r147_z", "r116_z"),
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
   ("r159_z", "r128_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_10", "candidate_vcat_7"),
   ("candidate_vadd_12", "candidate_vadd_18"),
   ("candidate_vadd_13", "candidate_vadd_19"),
   ("candidate_vadd_14", "candidate_vadd_20"),
   ("candidate_vadd_15", "candidate_vadd_12"),
   ("candidate_vadd_16", "candidate_vadd_13"),
   ("candidate_vadd_17", "candidate_vadd_14"),
   ("candidate_vadd_18", "candidate_vadd_15"),
   ("candidate_vadd_19", "candidate_vadd_16"),
   ("candidate_vadd_20", "candidate_vadd_17"),
   ("candidate_vadd_9", "candidate_vcat_8"),
   ("candidate_vcat_11", "candidate_vcat_5"),
   ("candidate_vcat_5", "candidate_vcat_11"),
   ("candidate_vcat_7", "candidate_vadd_10"),
   ("candidate_vcat_8", "candidate_vadd_9"),
   ("candidate_vmul_23", "candidate_vmul_33"),
   ("candidate_vmul_24", "candidate_vmul_34"),
   ("candidate_vmul_25", "candidate_vmul_35"),
   ("candidate_vmul_26", "candidate_vmul_36"),
   ("candidate_vmul_27", "candidate_vmul_37"),
   ("candidate_vmul_28", "candidate_vmul_38"),
   ("candidate_vmul_29", "candidate_vmul_39"),
   ("candidate_vmul_30", "candidate_vmul_40"),
   ("candidate_vmul_33", "candidate_vmul_23"),
   ("candidate_vmul_34", "candidate_vmul_24"),
   ("candidate_vmul_35", "candidate_vmul_25"),
   ("candidate_vmul_36", "candidate_vmul_26"),
   ("candidate_vmul_37", "candidate_vmul_27"),
   ("candidate_vmul_38", "candidate_vmul_28"),
   ("candidate_vmul_39", "candidate_vmul_29"),
   ("candidate_vmul_40", "candidate_vmul_30"),
   ("candidate_vslice_backward", "candidate_vslice_backward_6"),
   ("candidate_vslice_backward_1", "candidate_vslice_backward_7"),
   ("candidate_vslice_backward_2", "candidate_vslice_backward_8"),
   ("candidate_vslice_backward_3", "candidate_vslice_backward_9"),
   ("candidate_vslice_backward_6", "candidate_vslice_backward"),
   ("candidate_vslice_backward_7", "candidate_vslice_backward_1"),
   ("candidate_vslice_backward_8", "candidate_vslice_backward_2"),
   ("candidate_vslice_backward_9", "candidate_vslice_backward_3"),
   ("candidate_vsum_1", "candidate_vsum_3"),
   ("candidate_vsum_3", "candidate_vsum_1")]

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
  ["candidate_vadd_15", "candidate_vadd_16", "candidate_vadd_17", "candidate_vadd_18",
   "candidate_vadd_19", "candidate_vadd_20", "candidate_vcat_11", "candidate_vcat_7",
   "candidate_vcat_8", "candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_35",
   "candidate_vmul_36", "candidate_vmul_37", "candidate_vmul_38", "candidate_vmul_39",
   "candidate_vmul_40", "candidate_vneg", "candidate_vneg_1", "candidate_vslice_backward",
   "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vsum_3"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.RotarySource
