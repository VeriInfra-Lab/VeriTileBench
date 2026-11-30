import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r30_col", "r39_col"),
   ("r30_lane", "r39_lane"),
   ("r30_left", "r39_left"),
   ("r30_right", "r39_right"),
   ("r30_row", "r39_row"),
   ("r30_value", "r39_value"),
   ("r31_value", "r40_value"),
   ("r31_z", "r40_z"),
   ("r32_value", "r41_value"),
   ("r32_z", "r41_z"),
   ("r33_lane", "r42_lane"),
   ("r33_value", "r42_value"),
   ("r33_z", "r42_z"),
   ("r34_value", "r43_value"),
   ("r34_z", "r43_z"),
   ("r35_value", "r44_value"),
   ("r35_z", "r44_z"),
   ("r36_value", "r45_value"),
   ("r36_z", "r45_z"),
   ("r37_value", "r46_value"),
   ("r37_z", "r46_z"),
   ("r38_value", "r47_value"),
   ("r38_z", "r47_z"),
   ("r39_col", "r48_col"),
   ("r39_lane", "r48_lane"),
   ("r39_left", "r48_left"),
   ("r39_right", "r48_right"),
   ("r39_row", "r48_row"),
   ("r39_value", "r48_value"),
   ("r40_col", "r49_col"),
   ("r40_lane", "r49_lane"),
   ("r40_left", "r49_left"),
   ("r40_right", "r49_right"),
   ("r40_row", "r49_row"),
   ("r40_value", "r49_value"),
   ("r40_z", "r31_z"),
   ("r41_value", "r50_value"),
   ("r41_z", "r50_z"),
   ("r42_lane", "r33_lane"),
   ("r42_value", "r51_value"),
   ("r42_z", "r51_z"),
   ("r43_lane", "r52_lane"),
   ("r43_value", "r52_value"),
   ("r43_z", "r52_z"),
   ("r44_value", "r53_value"),
   ("r44_z", "r53_z"),
   ("r45_value", "r54_value"),
   ("r45_z", "r54_z"),
   ("r46_value", "r55_value"),
   ("r46_z", "r55_z"),
   ("r47_value", "r56_value"),
   ("r47_z", "r56_z"),
   ("r48_col", "r30_col"),
   ("r48_lane", "r30_lane"),
   ("r48_left", "r30_left"),
   ("r48_right", "r30_right"),
   ("r48_row", "r30_row"),
   ("r48_value", "r57_value"),
   ("r48_z", "r57_z"),
   ("r49_col", "r40_col"),
   ("r49_lane", "r40_lane"),
   ("r49_left", "r40_left"),
   ("r49_right", "r40_right"),
   ("r49_row", "r40_row"),
   ("r49_value", "r31_value"),
   ("r50_value", "r32_value"),
   ("r50_z", "r32_z"),
   ("r51_value", "r33_value"),
   ("r51_z", "r33_z"),
   ("r52_lane", "r43_lane"),
   ("r52_value", "r34_value"),
   ("r52_z", "r34_z"),
   ("r53_value", "r35_value"),
   ("r53_z", "r35_z"),
   ("r54_value", "r36_value"),
   ("r54_z", "r36_z"),
   ("r55_value", "r37_value"),
   ("r55_z", "r37_z"),
   ("r56_value", "r38_value"),
   ("r56_z", "r38_z"),
   ("r57_value", "r30_value"),
   ("r57_z", "r48_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vto_copy_5", "vto_copy_5"), ("vto_copy_5", "candidate_vto_copy_5"),
   ("candidate_vto_copy_6", "vto_copy_6"), ("vto_copy_6", "candidate_vto_copy_6"),
   ("candidate_vadd_2", "vadd_2"),
   ("candidate_vadd_3", "vadd_3"),
   ("candidate_vmean", "vmean"),
   ("candidate_vmean_1", "vmean_1"),
   ("candidate_vmm", "vmm"),
   ("candidate_vmm_1", "vmm_1"),
   ("candidate_vmm_2", "vmm_2"),
   ("candidate_vmul_10", "vmul_10"),
   ("candidate_vmul_11", "vmul_11"),
   ("candidate_vmul_12", "vmul_12"),
   ("candidate_vmul_9", "vmul_9"),
   ("candidate_vpow_2", "vpow_2"),
   ("candidate_vpow_3", "vpow_3"),
   ("candidate_vrsqrt", "vrsqrt"),
   ("candidate_vrsqrt_1", "vrsqrt_1"),
   ("candidate_vto_copy", "vto_copy"),
   ("candidate_vto_copy_1", "vto_copy_1"),
   ("candidate_vto_copy_18", "vto_copy_18"),
   ("candidate_vto_copy_19", "vto_copy_19"),
   ("candidate_vto_copy_2", "vto_copy_2"),
   ("candidate_vto_copy_20", "vto_copy_20"),
   ("candidate_vto_copy_21", "vto_copy_21"),
   ("candidate_vto_copy_3", "vto_copy_3"),
   ("candidate_vto_copy_4", "vto_copy_4"),
   ("vadd_2", "candidate_vadd_2"),
   ("vadd_3", "candidate_vadd_3"),
   ("vmean", "candidate_vmean"),
   ("vmean_1", "candidate_vmean_1"),
   ("vmm", "candidate_vmm"),
   ("vmm_1", "candidate_vmm_1"),
   ("vmm_2", "candidate_vmm_2"),
   ("vmul_10", "candidate_vmul_10"),
   ("vmul_11", "candidate_vmul_11"),
   ("vmul_12", "candidate_vmul_12"),
   ("vmul_9", "candidate_vmul_9"),
   ("vpow_2", "candidate_vpow_2"),
   ("vpow_3", "candidate_vpow_3"),
   ("vrsqrt", "candidate_vrsqrt"),
   ("vrsqrt_1", "candidate_vrsqrt_1"),
   ("vto_copy", "candidate_vto_copy"),
   ("vto_copy_1", "candidate_vto_copy_1"),
   ("vto_copy_18", "candidate_vto_copy_18"),
   ("vto_copy_19", "candidate_vto_copy_19"),
   ("vto_copy_2", "candidate_vto_copy_2"),
   ("vto_copy_20", "candidate_vto_copy_20"),
   ("vto_copy_21", "candidate_vto_copy_21"),
   ("vto_copy_3", "candidate_vto_copy_3"),
   ("vto_copy_4", "candidate_vto_copy_4")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_seqused_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_seqused_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_2", "candidate_vadd_3", "candidate_vmean", "candidate_vmean_1",
   "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul_10",
   "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_9", "candidate_vpow_2",
   "candidate_vpow_3", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2",
   "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_3", "candidate_vto_copy_4",
   "input0"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ReferenceProjection
